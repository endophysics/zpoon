use std::{env, fs, path::PathBuf, process::ExitCode};

fn main() -> ExitCode {
    let paths: Vec<_> = env::args_os().skip(1).map(PathBuf::from).collect();
    let (key, message, signature, context) = match paths.as_slice() {
        [key, message, signature] => (key, message, signature, None),
        [key, message, signature, context] => (key, message, signature, Some(context)),
        _ => {
            eprintln!("Usage: verify PUBLIC_KEY MESSAGE SIGNATURE [CONTEXT]");
            eprintln!("Each argument is a file. Without CONTEXT the context is empty.");
            return ExitCode::from(2);
        }
    };
    let read = |path: &PathBuf| fs::read(path).map_err(|e| format!("{}: {e}", path.display()));
    let inputs = (|| {
        let context = context.map(read).transpose()?.unwrap_or_default();
        Ok::<_, String>((read(key)?, read(message)?, read(signature)?, context))
    })();
    match inputs {
        Ok((key, message, signature, context))
            if zpq_blake2_160::verify(&key, &message, &context, &signature) =>
        {
            println!("Signature verified.");
            ExitCode::SUCCESS
        }
        Ok(_) => {
            eprintln!("Invalid signature.");
            ExitCode::FAILURE
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::from(2)
        }
    }
}
