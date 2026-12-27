module

import Zcash.Experimental.NU8.Acceptance.RedJubjub
meta import Zcash.Experimental.NU8.Acceptance.RedJubjub

open Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Experimental.NU8.Acceptance.RedJubjub
open Zcash.Runtime Zcash.Experimental.NU8 Zcash.Experimental.NU8.Authorization Zcash.Transaction.Digest

/-! This client needs only `zcashLean`. Its executable exercises the public
signature-use boundary on the three distinct, genuine H604 authorization
operands. Chain admission and proof verification are separate requirements. -/

example {i j e w} {x : Inputs w} (checked : CheckedInputs i j e x) {site : Site} {u : Use}
    (inPlan : Step.signature site u ∈ x.steps) :
    Zcash.Primitives.RedJubjub.ProtocolValid site.crypto u.key.val u.message.val u.signature :=
  checked.protocolSignature inPlan

example {i j e w} {x : Inputs w} (checked : CheckedInputs i j e x) :
    e.receipts.length = 2*w.spends.length + w.outputs.length + 1 :=
  checked.receiptCount

example {m q child} (installed : Installed m q child) :
    Zcash.Experimental.NU8.Acceptance.Source (meaning m) q child := installed.source

example {session pool observe limits native p trace es rows}
    (ran : Acceptance.Returned (NU8RedJubjub.run session pool observe limits native p trace) (.ok (es,rows))) :
    ∃ log, NU8RedJubjub.Writes observe 0 (Acceptance.MixedShielded.jobs p) es log ∧
      inspect p es = ⟨.ok (),log⟩ := by
  obtain ⟨_,_,executed⟩ := ran
  exact NU8RedJubjub.collected executed

example {p session traces q out} (enabled : p.localRedJubjub = true)
    (ran : Acceptance.Returned (NU8RedJubjub.productionAttempt p session traces q) (.ok out)) :
    Nonempty (NU8RedJubjub.Admitted q out) := by
  obtain ⟨_,_,executed⟩ := ran
  exact NU8RedJubjub.attempt_checked enabled executed

example {m q out} (a : NU8RedJubjub.Admitted q out) (prior : Acceptance.Fidelity (meaning m) q.before)
    (other : NU8RedJubjub.Semantics m q out a) :
    Installed m q out.after := a.installed prior other

example {p session traces c keys xs out} (enabled : p.localRedJubjub = true)
    (ran : Acceptance.Returned (Acceptance.Retained.switchM (NU8RedJubjub.productionAttempt p session traces)
      c keys xs) out) (success : out.failure = none) :
    ∃ base next, Acceptance.Retained.rewind c keys = .ok base ∧
      Selection.Replayed (@Acceptance.RetainedCore.install)
        (fun c x ready => Nonempty (NU8RedJubjub.Admitted (Acceptance.scope c.active.state.view c.generation x) ready))
        ⟨base,c.generation,c.session⟩ xs next := by
  obtain ⟨_,_,executed⟩ := ran
  obtain ⟨base,next,cut,ordered,_,_⟩ := NU8RedJubjub.retained_checked enabled executed success
  exact ⟨base,next,cut,ordered⟩

example {old p traces memo book budget key out} (enabled : p.localRedJubjub = true)
    (ran : Acceptance.Returned
      (Selection.publishM (NU8RedJubjub.productionValidators old p traces memo book budget) book key) out)
    (success : out.status = .published) :
    ∃ tip base next, key = Selection.ticket book tip ∧
      Selection.Matches out.book.current.active tip.path ∧
      Selection.Replayed (@Selection.install)
        (fun c x ok => NU8RedJubjub.PublishedEdge (NU8RedJubjub.productionValidators old p traces memo book budget) c x ok.image)
        ⟨base,book.current.generation,book.current.session⟩ (Selection.replacement book.current.active tip.path) next := by
  obtain ⟨_,_,executed⟩ := ran
  obtain ⟨tip,base,next,_,ticket,_,fresh,_,matched,_⟩ := NU8RedJubjub.publication_checked enabled executed success
  exact ⟨tip,base,next,ticket,matched,fresh⟩

/-- Original binding-only component issued by the pinned Sapling fixture actor:
two Output proofs, zero public delta and one independently frozen Binding. -/
private def bindingOnly : String := String.join [
    "0700008020a387879230e1420000000000010200fdea0500022a2f14bd01b1b154a6ab0d02cd924d288345c0ace1c81dcfece6e62d8d6a2a",
    "9f7ff8e90dbbaeb9b780d9a269e3a407bd0f14b5d918072bc64057cf6e7788d715ede905e604b86e1ccb832bae946de5c3283cf46320899a",
    "ab98d9a486dffd72e88696b91e78880ed52fff9bca5cafce799e6f394c04a8a0db42da946a22570de16d1a96debed08328eb7005131f2c82",
    "9e13eb3689b41614556ec56ebc2cdbeb95a71a0c5c3ee4842ef9ba2f19c9e3a0be0ef9b5d6298c2cb6032cb8ff3911bbe954f4c5ce6b96a0",
    "9fcc985431b974742e8523fe83bf6c764a62faaf72b1bba5ba1a8b9fa5d51d720d4319dec3b97e17969f85ec22cce056de943f506c9ec82e",
    "67f8f31b7c236f0bab4673406c713da51856c64f44322b2b5cdf683f70372437c4279cdaaaccc3533c4f50c29dfc25d79708088789d588d6",
    "bf6018758afa5c028c48b3b82e12ec158fcfa33554126c78a5105dc8c60c2d5fe274fa48a675f1857e14999f7c0a751d17c331694d5852e5",
    "d7d9035354c49b35ee62403e197ed634238486812293870662acc8568ebc0cc14ec14eb71eedd5e8c4d7f6427f4bc66b00ac3842067d29c4",
    "0f735d9a34617a702e6d606cc28cba999250fc456e4ff99391c18d543aeb4d8a22e233eedb26b0d2eba26d603bb528c60390377fcc17279a",
    "162ad206c2cc65a5377938bce58c68e88d435d90bb8a20e013228340ed2c2e454516c56b883ddd533a41f76a45d8b4c18231cbaa8c6984ac",
    "39edccabe325430c2519b7ace9d4b4061ab32bec4e5d6bbec6755af65a79ccc6118acab19d104d4e6ee8204977445fc49648a3f3e9e6428c",
    "fcd7ade48324dbaa8aa4a0ec3688a92dd383a70fd58aa5838e6798670164cd527777ba9174ec87f7efdda49781e03abd93a547a7c65f33ff",
    "f89642da319b385546053d981773a4f723e823f0c48f16a6a3c03781d4a7ff32d20fd504baac9db3a11639254e11a47854d849555f845ef1",
    "c666f79261f8a488a585a0b37dc65572b92d8f14e70f15cc14135451a46abfd0ac9951d66bb6a4ee6c5eb8600b8e7b3b304ba619270cdf89",
    "a8caa900c18cfaf4eedf1d7cfd0bda3ec8ec16003e0bcad2191e366271da70278066ea2fa0103574ecc8334bcbf0aa98054e04ecf1c60761",
    "d0acc74222dcbbe2956bb4edd76262b603e56088736f0d603ee5ce7c762b28ff6ec4ceb23dd948056cfc084d6a48cdca0fc951abe8c770d8",
    "a419ea477cb63e9f8df9fb0ccc4303abdf6bc225a60dbe686194872d0a2ca8bf5bce421aa166c555cdbb04385d8f6908ab68452f3382a237",
    "778f3ec4bc865ff2d0663e4085f03d9513196d5cad222fd2bf6f8cf382201d89620c3f1fb37a2ee3f680e52d89364471cc11c53cc7cdb6cf",
    "ad2c6a0bca4627c14ab4ef9a3562ac87f194ad33a6d205df24d06285f395e1fae920fbee9a40dd7c859d8da9efd7345d75c5501c0dcf834f",
    "96de789ad3e7507bc58d1b340a05c2bc17626922a14433879ee7204a8f9d0f75bfc42f027f61f885d59aa4a168960f71253e1beb4a678484",
    "5859b218af63ba8ac31159b6ec63ca0d45943a4eba73917be958611b7b11d409b915ccf691314c2f6f2b655b7959f254dbe6744e711f82a8",
    "edc6b468194fd0a281c5af70f37e5e0fbbe6aac8b30931b0099f10c242599c14f0b92936f307df0f309eefd6d2bc34a61c8e258d066dd6a2",
    "02e995ba4f4cf9fb51aa0de09ee9d595ac8feaa844d06bc36c4efa43afdf2b7c503d83d9723e4b2f4875116bcbf6a24190cd7ea38dcb2e2c",
    "bab5524037055416259ab9e2a3a735147ccff7953f3b6063f5fd5c1aa87bc0e461ea7253f878d52cec19954ab598a7aed032a47892a76d7a",
    "f1de43113852407216d46a97c927fec4a3b8bbd4aaa016b785474414705848b9749827c3b43947cc5cf7f602d3189ee126800bc7b373431f",
    "03c5d917269ec9ee67e9311b431df0d6978d036379b30c84a0b6739578df9b7f0dd9e1cc570234637f6242e5715e4a3d9cc29ceb1f570b79",
    "a8beb3834f95ae5b230b59d7a55e560af0f1265f029895b7bd261d4ed2d23d3633c20074992930f4e873cb7fe484bda50669ccc720b78278",
    "f9d5c7f809b7becfcba7d45cc8b02d34cde42c23cb0e1ab872010200fdc201b63f73a2b952a11f37478525d0b25f00603cf5264b481e7cbe",
    "3c3114ed5e7ece3108836f815d3fed21362b34869c23f6b008808a9d675857cacd2abaae16157fae753b8fcc9107e13934d1065089fa2123",
    "494a327b4bf5cb235ef6fffc9eab8b0db3748f9e26c33ec3a03c99c3ec293784e505935c195031f2be166ac7cf71c43ebce9c231da79160f",
    "75fb3f93b9855d90b766a13f23487d06d117ce257facba710fa2a0e2a5552ad52a7341fc408df38489e29f84f0c7a3d433723d6be2d32eb7",
    "74aa6b677eadba5c957a34b2f0cb09cad916d09e58f6e9ea536a6becd7feab16a33ea197d68bf09b25a82cd6981378a02955d124b1f5bc53",
    "d86851de0c22cd68ed26b776780c144dccef2dd0c5f9f3f0a7bb5645fd69b74e90d466e77f0c7910f329ff0f18899df2af548491c76b39ea",
    "24cff07415fba55d636d8cb2b5e285305210e2d56311dcd369b10107546bab886a2763e4f281199b2d2e2140aa7cfe01f35930dd45066ecd",
    "0515ff1e4da728df40de0c3d3895b2ad757e373851affe0100ddb83c87a6c8857a54c0ba49bd23d2a029a1b6a249474a30c9c4249ecd88d1",
    "37187bb624080fdb5a384ef15b1cf0a35efaef86036e1597a705645ba35de6920d"]

private def word (n : Hash32) : Zcash.Primitives.Blake2b256.Digest := ⟨n.toWireBytes,by simp⟩

private def exerciseCapability : IO Unit := do
  let raw ← IO.ofExcept (Zcash.Runtime.LegacyIdentity.decodeHex (.str bindingOnly))
  let read := fun bytes : ByteArray => V7.decode bytes.size ⟨bytes,0,bytes.size⟩
  let .ok v := read raw | throw (IO.userError "original binding-only envelope")
  let some source := v.shielded.sapling | throw (IO.userError "no original Sapling bundle")
  let message := word 0xd97d3ece4de17a0405eef095cfab85ed9eba808f4bee1d78c1d78e4d09c0e79a
  let .sapling plan := Shielded.fill (.sapling source) [] message | throw (IO.userError "no original Sapling plan")
  let cut : Fees.Cut := ⟨"f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e",
    Fees.revision,some 600,1250000000,
    (0x00290d3627536c8db18d7c2fa10ed33bc939e768128cce6d431f930d8c8998da : Hash32).toWireBytes,603,604⟩
  let tx ← IO.ofExcept (Zcash.Runtime.LegacyIdentity.decodeHex (.str
    "6256ad882f2edea57028d1008dbf4fc4f3191667eca2aff38f8cffb25bba937f"))
  let auth ← IO.ofExcept (Zcash.Runtime.LegacyIdentity.decodeHex (.str
    "817323fe9fe25d8f3ef2816d1ade9bf9a73524e96ace0f52fd736de943ef4527"))
  let some txid := Hash32.ofWireBytes tx | throw (IO.userError "fixture transaction digest")
  let some authid := Hash32.ofWireBytes auth | throw (IO.userError "fixture authorization digest")
  let job : Shielded.Job := ⟨cut,1,0,word txid,word authid,.sapling plan⟩
  let [o0,o1] := plan.outputs | throw (IO.userError "missing original Output sites")
  let key : Hash32 := 0xf17e50f183a96f16532ed9cde642187ecc1d20c5f5f8b8fa6e37200426c2a2eb
  -- Frozen native operands. No prover, parameter loading or contextual chain
  -- admission is claimed by this dependency-only client.
  let proof := fun i (o : Shielded.Output) (row : List Hash32) =>
    (⟨⟨.outputProof i,.proof [row] (o.proof.extract raw)⟩,true⟩ : Shielded.Receipt)
  let e : Acceptance.MixedShielded.Evidence := ⟨key,[
    proof 0 o0 [0x031e226d12ff6247c14fa0659b2ce2a791209a0ea2b33a7e001e1af88ffbc0ab,
      0x1f2a6a8d2de6e6eccf1dc8e1acc04583284d92cd020daba654b1b101bd142f2a,
      0x6ec265370eeade0a592d707b98ac4fa9a2e820a0ae5184de0571cfed90937071,
      0x6872fddf86a4d998ab9a892063f43c28c3e56d94ae2b83cb1c6eb804e605e9ed,
      0x15d788776ecf5740c62b0718d9b5140fbd07a4e369a2d980b7b9aebb0de9f87f],
    proof 1 o1 [0x176c69880c57df024a434c863d05babada5f5a15b1ee0ef4cf49ad07e76ae60c,
      0x7162361e19d2ca0b3e0016ecc83eda0bfd7c1ddfeef4fa8cc100a9caa889df0c,
      0x6d50e8a24f7e47ef501d9e0e703712c8878811fd48cb35fb258ad21221f1810a,
      0x3db2cec46eff282b767ccee53e600d6f738860e503b66262d7edb46b95e2bbdc,
      0x2242c7acd06107c6f1ec044e0598aaf0cb4b33c8ec743510a02fea66802770da],
    ⟨⟨.binding,.signature key message plan.binding.signature⟩,true⟩]⟩
  let log ← IO.mkRef ([] : List Observation)
  let observe : NU8RedJubjub.Observers := ⟨fun rows => log.modify (· ++ rows),none⟩
  unless (← NU8RedJubjub.check observe 0 (.modern job) e).isOk do
    throw (IO.userError "genuine concrete binding check failed")
  let [row] ← log.get | throw (IO.userError "expected one reached Binding operation")
  unless row.site == .binding && row.accepted && row.native do
    throw (IO.userError "wrong concrete Binding observation")
  let altered := raw.set! source.body.auth.binding.info.start 1
  let .ok foreign := read altered | throw (IO.userError "metadata is retained by the parser")
  let some foreignSource := foreign.shielded.sapling | throw (IO.userError "altered Sapling bundle missing")
  let .sapling alteredPlan := Shielded.fill (.sapling foreignSource) [] message |
    throw (IO.userError "altered Sapling plan missing")
  let .error (.unsupported "Sapling signature variant") :=
    (checkJob 0 (.modern {job with bundle := .sapling alteredPlan}) e).result |
      throw (IO.userError "typed checker did not refuse unsupported metadata")
  let .ok () := Policy.checkEnvelope v.envelope | throw (IO.userError "supported envelope policy prerequisite")
  unless Policy.metadataAllowed v do throw (IO.userError "supported metadata policy prerequisite")
  let .error metadata := Policy.checkAdmission [("metadata",Policy.metadataAllowed foreign)] |
    throw (IO.userError "policy accepted unknown metadata")
  let .rejected "metadata" := Economics.classify (.preflight metadata) |
    throw (IO.userError "unknown metadata was not a policy rejection")
  let inactive := {v.envelope with effects := v.envelope.effects.map (fun x =>
    {x with item := {x.item with key := {x.item.key with variant := 1}}})}
  let .error inactiveReason := Policy.checkEnvelope inactive |
    throw (IO.userError "policy accepted inactive bundle key")
  let .rejected "activation" := Economics.classify (.preflight inactiveReason) |
    throw (IO.userError "inactive registry entry was not a policy rejection")
  IO.println "ok: genuine concrete Binding callback; unsupported typed metadata, rejected policy metadata and inactive key"

private def operand (pk m lo hi : Hash32) : IO Use := do
  let some key := Jubjub.decode pk.toWireBytes | throw (IO.userError "noncanonical fixture key")
  return ⟨key,⟨m.toWireBytes,by simp⟩,lo.toWireBytes ++ hi.toWireBytes⟩

public def main : IO Unit := do
  -- H604-zero, transaction 1. Words are numerals in little-endian wire order.
  let first ← operand
    0xcf16961534f9dbef85d33eb9f92be8d0d21c9e1e4b3f9a446b818b2a6edad0e2
    0x5c11a25600e17ed62c595c438ec04f86bc449e606600498f846aac71500e8799
    0x193abb2352650b1532eabe2816f5c2716fe1b4d7a95094f52b1efcaba3ff25d2
    0x043b6dce4580b053a0af548bd2bb285fca25c01ca6009074796dafdc2ec8f19e
  let second ← operand
    0xbbff62ac5dc334b65f46973687e7dcacf112e5c490d919da2ede1a799b92de13
    0xb30a51bcdc70840394ac7852526723fe9102c74edf9e813e01745a7bdb0656d2
    0xbfabd16db4c52d47c9e4d183e83e52cceafcee53bdd3315850598bcac0406cc7
    0x01f616811de48f88e1c1e00ddbe90bb45fe715ce577ef975cd822a5053a5f307
  let binding ← operand
    0x532c1a351913f5133cf23a3759c11a65352dda08e227aa65f89576bee0ba33a0
    0xf59056d6c0e1e95beced65630e57a1017db8b3c4932a4d55d464b9e81e814a32
    0xb0b7a161d576f6c4878b04ad5156cdf29e8deb83d766712f1864badaa0ebd3f0
    0x038ced93a5879476f92288c84027d09b01c51935b86e69ddc5f57e228d7999eb
  unless first.verify (.spend 0) && second.verify (.spend 1) && binding.verify .binding do
    throw (IO.userError "genuine V7 signatures rejected")
  if ({first with message := second.message} : Use).verify (.spend 0) || binding.verify (.spend 0) then
    throw (IO.userError "foreign message or role accepted")
  IO.println "ok: genuine V7 SpendAuth slots and independent Binding slot; changed message and role rejected"
  exerciseCapability
