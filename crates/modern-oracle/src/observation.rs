// Included in the isolated zebra-chain overlay, not the production checkout.
#[allow(missing_docs)]
pub mod transition {
    use sha2::{Digest, Sha256};
    use std::{cell::RefCell, sync::{Arc, Mutex}};

    #[derive(Debug, serde::Serialize)]
    pub struct Record {
        request: String,
        occurrence: usize,
        txid: String,
        pool: String,
        index: usize,
        context: String,
        #[serde(flatten)]
        event: Event,
    }

    #[derive(Debug, serde::Serialize)]
    #[serde(tag = "event", rename_all = "camelCase")]
    pub enum Event {
        Dispatch { role: &'static str, message: String },
        Cache { result: &'static str },
        Checker,
        Legacy { message: String },
        Bonsai { key: String, message: String, signing: String, signature: String, accepted: bool },
    }

    #[derive(Debug)]
    struct Request {
        id: String,
        at: u32,
        detail: bool,
        // Taking the buffer closes only this request. Outstanding Rayon work
        // still holds this Arc and can never write to a successor's buffer.
        log: Mutex<Option<(Vec<String>, Vec<Record>)>>,
    }

    #[derive(Debug, Clone)]
    pub struct Owner(Arc<Request>);
    impl PartialEq for Owner {
        fn eq(&self, other: &Self) -> bool { Arc::ptr_eq(&self.0, &other.0) }
    }
    impl Eq for Owner {}

    // Only the synchronous block entry and state accounting hooks use this
    // slot. The transaction futures and native callbacks have explicit owners.
    static ENTRY: Mutex<Option<Owner>> = Mutex::new(None);

    pub fn begin(id: String, at: u32, enabled: bool, detail: bool) -> Owner {
        let owner = Owner(Arc::new(Request {
            id, at, detail: enabled && detail,
            log: Mutex::new(enabled.then(|| (Vec::new(), Vec::new()))),
        }));
        assert!(ENTRY.lock().unwrap().replace(owner.clone()).is_none());
        owner
    }

    pub fn capture() -> Owner { ENTRY.lock().unwrap().as_ref().unwrap().clone() }
    pub fn accounting(event: std::fmt::Arguments<'_>) {
        if let Some(owner) = ENTRY.lock().unwrap().as_ref() { owner.note(event); }
    }
    pub fn digest(bytes: &[u8]) -> String { hex::encode(bytes) }

    impl Owner {
        pub fn id(&self) -> &str { &self.0.id }
        pub fn now(&self) -> chrono::DateTime<chrono::Utc> {
            chrono::DateTime::from_timestamp(i64::from(self.0.at), 0).unwrap()
        }
        pub fn note(&self, event: std::fmt::Arguments<'_>) {
            if let Some((stages, _)) = self.0.log.lock().unwrap().as_mut() {
                stages.push(event.to_string());
            }
        }
        pub fn transaction(&self, occurrence: usize, txid: [u8; 32]) -> Transaction {
            Transaction { owner: self.clone(), occurrence, txid }
        }
        pub fn finish(&self) -> (Vec<String>, Vec<Record>) {
            assert!(ENTRY.lock().unwrap().take().as_ref() == Some(self));
            self.0.log.lock().unwrap().take().unwrap_or_default()
        }
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct Transaction { pub owner: Owner, occurrence: usize, txid: [u8; 32] }
    impl Transaction {
        pub fn record(&self, pool: &str, index: usize, context: &[u8], event: Event) {
            if !self.owner.0.detail { return; }
            if let Some((_, ops)) = self.owner.0.log.lock().unwrap().as_mut() {
                ops.push(Record { request: self.owner.id().to_owned(), occurrence: self.occurrence,
                    txid: digest(&self.txid), pool: pool.to_owned(), index, context: digest(context), event });
            }
        }
        pub fn dispatch(&self, pool: &str, index: usize, role: &'static str, message: &[u8]) {
            self.record(pool, index, &[], Event::Dispatch { role, message: digest(message) });
        }
        pub fn messages(&self, pool: &str, sites: &[crate::transaction::SigHash], binding: &crate::transaction::SigHash) {
            for (i, message) in sites.iter().enumerate() {
                self.dispatch(pool, i, if pool == "Sapling" { "spendSignature" } else { "actionSignature" }, &message.0);
            }
            self.dispatch(pool, 0, "binding", &binding.0);
        }
    }

    // The production interpreter invokes its checker synchronously on the
    // Rayon thread. Scope precisely that call, restoring even on unwind.
    pub struct Script {
        pub tx: Transaction, pub pool: &'static str, pub index: usize, pub context: [u8; 32],
    }
    std::thread_local!(static SCRIPT: RefCell<Option<Script>> = const { RefCell::new(None) });
    struct Reset(Option<Script>);
    impl Drop for Reset {
        fn drop(&mut self) { SCRIPT.with(|slot| slot.replace(self.0.take())); }
    }
    impl Script {
        pub fn run<T>(self, verify: impl FnOnce() -> T) -> T {
            let _guard = Reset(SCRIPT.with(|slot| slot.replace(Some(self))));
            verify()
        }
    }
    pub fn callback(event: Event) {
        SCRIPT.with_borrow(|slot| {
            if let Some(s) = slot { s.tx.record(s.pool, s.index, &s.context, event); }
        });
    }
    pub fn bonsai(key: &[u8], message: &[u8], signing: &[u8], signature: &[u8], accepted: bool) {
        callback(Event::Bonsai { key: digest(&Sha256::digest(key)), message: digest(message),
            signing: digest(signing), signature: digest(&Sha256::digest(signature)), accepted });
    }
}
