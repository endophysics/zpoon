use reddsa::{orchard, Signature, SigType, VerificationKey};
use std::io::{self, BufRead, Write};

fn decode(text: &str) -> Result<Vec<u8>, &'static str> {
    fn nibble(byte: u8) -> Result<u8, &'static str> {
        match byte {
            b'0'..=b'9' => Ok(byte - b'0'),
            b'a'..=b'f' => Ok(byte - b'a' + 10),
            _ => Err("expected lowercase hex"),
        }
    }

    if text.len() % 2 != 0 {
        return Err("odd hex length");
    }
    text.as_bytes()
        .chunks_exact(2)
        .map(|pair| Ok(nibble(pair[0])? * 16 + nibble(pair[1])?))
        .collect()
}

fn verify<T: SigType>(key: &[u8], message: &[u8], signature: &[u8]) -> bool {
    let (Ok(key), Ok(signature)) = (<[u8; 32]>::try_from(key), <[u8; 64]>::try_from(signature))
    else {
        return false;
    };
    VerificationKey::<T>::try_from(key)
        .and_then(|key| key.verify(message, &Signature::<T>::from(signature)))
        .is_ok()
}

fn observe(line: &str, output: &mut impl Write) -> Result<(), Box<dyn std::error::Error>> {
    let fields = line.split('\t').collect::<Vec<_>>();
    let [id, role, key, message, signature] = fields.as_slice() else {
        return Err("expected five tab-separated fields".into());
    };
    if id.is_empty() {
        return Err("empty case ID".into());
    }
    let (key, message, signature) = (decode(key)?, decode(message)?, decode(signature)?);
    let valid = match *role {
        "spendAuth" => verify::<orchard::SpendAuth>(&key, &message, &signature),
        "binding" => verify::<orchard::Binding>(&key, &message, &signature),
        _ => return Err("unknown RedPallas role".into()),
    };
    writeln!(output, "{id}\t{valid}")?;
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut input = io::stdin().lock();
    let mut output = io::BufWriter::new(io::stdout().lock());
    let mut line = String::new();
    while input.read_line(&mut line)? != 0 {
        observe(line.strip_suffix('\n').ok_or("expected newline-terminated row")?, &mut output)?;
        line.clear();
    }
    output.flush()?;
    Ok(())
}
