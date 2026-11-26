use std::{fs, io::{self, Write}, path::Path, process, thread, time::Duration};

#[cfg(target_os = "macos")]
type Mode = u16;
#[cfg(not(target_os = "macos"))]
type Mode = u32;
extern "C" {
    fn mkfifo(path: *const std::ffi::c_char, mode: Mode) -> i32;
    fn setsid() -> i32;
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mode = Path::new(&args[0]).file_stem().unwrap().to_str().unwrap();
    let input = &args[1];
    let output = &args[2];
    if args.iter().any(|arg| arg == "--escaped-pipe-child") {
        assert_ne!(unsafe { setsid() }, -1);
        io::stdout().write_all(b"escaped-pipe-stdout\n").unwrap();
        io::stdout().flush().unwrap();
        io::stderr().write_all(b"escaped-pipe-stderr\n").unwrap();
        io::stderr().flush().unwrap();
        fs::write(format!("{output}.ready"), b"ready").unwrap();
        loop {
            thread::sleep(Duration::from_secs(60));
        }
    }
    match mode {
        "crash-worker" => process::abort(),
        "hung-worker" => {
            if !args.iter().any(|a|a=="--descendant") {
                let child = process::Command::new(&args[0]).args([input, output, "--descendant"]).spawn().unwrap();
                fs::write(format!("{output}.pid"), child.id().to_string()).unwrap();
            }
            loop {thread::sleep(Duration::from_secs(60));}
        }
        "logs-worker" => {
            let bytes = [b'x'; 4096];
            let mut out = io::stdout().lock();
            let mut err = io::stderr().lock();
            loop {out.write_all(&bytes).unwrap();err.write_all(&bytes).unwrap();}
        }
        "oversized-worker" => {fs::write(output,vec![0;1048577]).unwrap();}
        "stale-worker" => {},
        "escaped-pipe-worker" => {
            let child = process::Command::new(&args[0])
                .args([input, output, "--escaped-pipe-child"])
                .spawn()
                .unwrap();
            let ready = format!("{output}.ready");
            for _ in 0..1_000 {
                if Path::new(&ready).exists() {
                    fs::write(format!("{output}.pid"), child.id().to_string()).unwrap();
                    return;
                }
                thread::sleep(Duration::from_millis(1));
            }
            panic!("detached child did not create readiness marker");
        }
        "fifo-worker" => {
            let path = std::ffi::CString::new(output.as_str()).unwrap();
            assert_eq!(unsafe { mkfifo(path.as_ptr(), 0o600) }, 0);
        }
        _ => {
            let bytes = fs::read(input).unwrap();
            let mut response = bytes[..48].to_vec();
            response[..4].copy_from_slice(b"BZCR");
            let operation = u32::from_le_bytes(bytes[8..12].try_into().unwrap());
            let count = u32::from_le_bytes(bytes[44..48].try_into().unwrap());
            let mut cursor=48;
            for _ in 0..count {
                let mut id = u32::from_le_bytes(bytes[cursor..cursor+4].try_into().unwrap());
                let len = u32::from_le_bytes(bytes[cursor+4..cursor+8].try_into().unwrap()) as usize;
                cursor+=8;
                if mode=="wrong-id-worker" {id=id.wrapping_add(1);}
                response.extend(id.to_le_bytes());
                let code:u32=if mode=="bad-code-worker" {99}else{0};
                response.extend(code.to_le_bytes());
                if operation==0 {response.extend((len as u32).to_le_bytes());response.extend(&bytes[cursor..cursor+len]);}
                else {response.extend(0u32.to_le_bytes());}
                cursor+=len;
            }
            match mode {
                "wrong-digest-worker" => response[12]^=1,
                "missing-result-worker" => {response.truncate(48);},
                "wrong-length-worker" => response[56..60].copy_from_slice(&u32::MAX.to_le_bytes()),
                "extra-bytes-worker" => response.push(0),
                "reject-worker" => {
                    let mut at=48;
                    while at<response.len(){response[at+4..at+8].copy_from_slice(&2u32.to_le_bytes());at+=12;}
                }
                _=>{},
            }
            fs::write(output,response).unwrap();
        }
    }
}
