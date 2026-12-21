#include "adapter_common.hpp"
#include "primitives/transaction.h"
#include "script/interpreter.h"
#include "pubkey.h"
#include "streams.h"
#include "version.h"
#include <cstring>
using namespace historical_eras;
#ifdef OBSERVER_INSTRUMENTED
std::vector<unsigned char> observer_preimage;
#endif

static std::string hex(const unsigned char* a, const unsigned char* b) { return HexStr(a,b); }
static std::string hex(const std::vector<unsigned char>& b) { return HexStr(b.begin(), b.end()); }
static CScript script(const UniValue& v) { auto b=HexBytes(v,"script",1000000); return CScript(b.begin(),b.end()); }

class RecordingChecker : public TransactionSignatureChecker {
    mutable UniValue* current = nullptr;
public:
    mutable UniValue calls{UniValue::VARR};
    RecordingChecker(const CTransaction* tx, unsigned n, CAmount amount) : TransactionSignatureChecker(tx,n,amount) {}
    bool CheckSig(const std::vector<unsigned char>& sig, const std::vector<unsigned char>& key, const CScript& code, uint32_t branch) const override {
        UniValue call(UniValue::VOBJ); call.pushKV("signature",hex(sig)); call.pushKV("pubkey",hex(key));
        call.pushKV("scriptCode",HexStr(code.begin(),code.end()));
#ifdef OBSERVER_INSTRUMENTED
        observer_preimage.clear();
#endif
        current=&call;
        bool result=TransactionSignatureChecker::CheckSig(sig,key,code,branch);
        current=nullptr;
#ifdef OBSERVER_INSTRUMENTED
        if (!observer_preimage.empty()) call.pushKV("preimage",hex(observer_preimage));
#endif
        call.pushKV("result",UniValue(result)); calls.push_back(call); return result;
    }
protected:
    bool VerifySignature(const std::vector<unsigned char>& sig, const CPubKey& key, const uint256& hash) const override {
        bool result=TransactionSignatureChecker::VerifySignature(sig,key,hash);
        current->pushKV("digest",hex(hash.begin(),hash.end())); current->pushKV("verify",UniValue(result)); return result;
    }
};

static UniValue run(const UniValue& req) {
    auto raw=HexBytes(Field(req,"raw"),"raw",10000000,false);
    CDataStream stream(raw,SER_NETWORK,PROTOCOL_VERSION); CTransaction tx; stream >> tx;
    if (!stream.empty()) throw WireError("transaction trailing bytes");
    auto branch=Natural(Field(req,"branch"),"branch",UINT32_MAX);
    UniValue out(UniValue::VOBJ); out.pushKV("id",Field(req,"id"));
    if (String(Field(req,"family"),"family") == "raw") {
        const UniValue& target=Field(req,"target");
        unsigned n=target.isNull()?NOT_AN_INPUT:Natural(target,"target",UINT32_MAX);
        uint32_t bits=Natural(Field(req,"hashType"),"hashType",UINT32_MAX); int type; static_assert(sizeof(type)==sizeof(bits),"int width"); std::memcpy(&type,&bits,4);
        if (n==NOT_AN_INPUT && (bits&0x80) && !tx.fOverwintered) { out.pushKV("error","sentinel-acp-domain"); return out; }
#ifdef OBSERVER_INSTRUMENTED
        observer_preimage.clear();
#endif
        try {
            uint256 digest=SignatureHash(script(Field(req,"scriptCode")),tx,n,type,Integer(Field(req,"amount"),"amount"),branch,nullptr);
            out.pushKV("digest",hex(digest.begin(),digest.end()));
#ifdef OBSERVER_INSTRUMENTED
            out.pushKV("preimage",hex(observer_preimage));
#endif
        } catch (const std::logic_error& e) { out.pushKV("error",std::string(e.what())); }
    } else {
        auto prev=Field(req,"previousOutputs"); if (prev.size()!=tx.vin.size()) throw WireError("previous output count mismatch");
        UniValue inputs(UniValue::VARR); bool all=true;
        for (size_t i=0;i<tx.vin.size();++i) {
            RecordingChecker checker(&tx,i,Integer(Field(prev[i],"value"),"value")); ScriptError error=SCRIPT_ERR_OK;
            bool ok=VerifyScript(tx.vin[i].scriptSig,script(Field(prev[i],"scriptPubKey")),SCRIPT_VERIFY_P2SH|SCRIPT_VERIFY_CHECKLOCKTIMEVERIFY,checker,branch,&error);
            UniValue entry(UniValue::VOBJ); entry.pushKV("inputIndex",Number((unsigned)i)); entry.pushKV("valid",UniValue(ok)); entry.pushKV("error",Number((int)error)); entry.pushKV("calls",checker.calls); inputs.push_back(entry);
            if (!ok) { all=false; break; }
        }
        out.pushKV("valid",UniValue(all)); out.pushKV("inputs",inputs);
    }
    return out;
}
int main() {
    ECCVerifyHandle ecc;
    std::string line;
    while (std::getline(std::cin,line)) {
        try { UniValue request; if (!request.read(line)) throw WireError("invalid json"); std::cout << run(request).write() << std::endl; }
        catch (const std::exception& e) { UniValue out(UniValue::VOBJ); out.pushKV("observerError",std::string(e.what())); std::cout << out.write() << std::endl; }
    }
}
