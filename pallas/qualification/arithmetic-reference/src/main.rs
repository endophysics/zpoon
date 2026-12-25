use ff::{FromUniformBytes, PrimeField};
use group::{Curve, Group, GroupEncoding};
use orchard::value::{NoteValue, ValueCommitment, ValueCommitTrapdoor};
use pasta_curves::{arithmetic::{CurveAffine, CurveExt}, pallas};

type Word = [u8; 32];
const ZERO: Word = [0; 32];
const Q: &str = "40000000000000000000000000000000224698fc094cf91b992d30ed00000001";
const R: &str = "40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001";

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn le(be: &str) -> Vec<u8> {
    be.as_bytes().rchunks_exact(2)
        .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
        .collect()
}

fn small(n: u8) -> Word {
    let mut bytes = ZERO;
    bytes[0] = n;
    bytes
}

fn coordinates(point: pallas::Point) -> (Word, Word) {
    let affine = point.to_affine();
    let coords = Option::<pasta_curves::arithmetic::Coordinates<pallas::Affine>>::from(affine.coordinates());
    coords.map_or((ZERO, ZERO), |c| (c.x().to_repr(), c.y().to_repr()))
}

fn witness(point: pallas::Point) -> String {
    let (x, y) = coordinates(point);
    format!("{}/{}/{}", hex(&point.to_bytes()), hex(&x), hex(&y))
}

fn emit(id: &str, operation: &str, a: &str, b: &str, result: &str) {
    println!("{id}\t{operation}\t{a}\t{b}\t{result}");
}

fn field(id: &str, bytes: &[u8]) {
    let result = <&Word>::try_from(bytes).ok().and_then(|b| Option::<pallas::Base>::from(pallas::Base::from_repr(*b)))
        .map_or_else(|| "none".into(), |f| hex(&f.to_repr()));
    emit(id, "field", &hex(bytes), "-", &result);
}

fn point(id: &str, bytes: &[u8]) {
    let result = <&Word>::try_from(bytes).ok().and_then(|b| Option::from(pallas::Point::from_bytes(b)))
        .map_or_else(|| "none".into(), witness);
    emit(id, "point", &hex(bytes), "-", &result);
}

fn add(id: &str, a: pallas::Point, b: pallas::Point) {
    emit(id, "add", &hex(&a.to_bytes()), &hex(&b.to_bytes()), &witness(a + b));
}

fn integer_hex(negative: bool, magnitude: &[u8]) -> String {
    let be: String = magnitude.iter().rev().map(|b| format!("{b:02x}")).collect();
    format!("{}0x{be}", if negative { "-" } else { "" })
}

fn scale(id: &str, operation: &str, point: pallas::Point, negative: bool, magnitude: &[u8]) {
    let mut wide = [0; 64];
    wide[..magnitude.len()].copy_from_slice(magnitude);
    let mut scalar = pallas::Scalar::from_uniform_bytes(&wide);
    if negative { scalar = -scalar; }
    let input = if operation == "lift" { hex(magnitude) } else { integer_hex(negative, magnitude) };
    emit(id, operation, &hex(&point.to_bytes()), &input, &witness(point * scalar));
}

fn key(words: &[Word], balance: i64) -> Word {
    let magnitude = NoteValue::from_raw(balance.unsigned_abs());
    let zero = NoteValue::from_raw(0);
    let signed = if balance < 0 { zero - magnitude } else { magnitude - zero };
    let no_blinding = ValueCommitTrapdoor::from_bytes(ZERO).unwrap();
    let sum: ValueCommitment = words.iter().map(|w| ValueCommitment::from_bytes(w).unwrap()).sum();
    (sum - ValueCommitment::derive(signed, no_blinding)).to_bytes()
}

fn words_input(words: &[Word]) -> String {
    if words.is_empty() { "-".into() } else { words.iter().map(|w| hex(w)).collect::<Vec<_>>().join(",") }
}

fn fold(id: &str, words: &[Word], balance: i64) {
    emit(id, "fold", &words_input(words), &balance.to_string(), &hex(&key(words, balance)));
}

fn basepoint(name: &str, domain: &str, message: &[u8]) -> pallas::Point {
    let expected = pallas::Point::hash_to_curve(domain)(message);
    let one = small(1);
    let bytes = match name {
        "value" => ValueCommitment::derive(NoteValue::from_raw(1) - NoteValue::from_raw(0),
            ValueCommitTrapdoor::from_bytes(ZERO).unwrap()).to_bytes(),
        "randomness" => {
            let sk = reddsa::SigningKey::<reddsa::orchard::Binding>::from_bytes(&one).unwrap();
            reddsa::VerificationKey::from(&sk).into()
        }
        "spend" => {
            let sk = reddsa::SigningKey::<reddsa::orchard::SpendAuth>::from_bytes(&one).unwrap();
            reddsa::VerificationKey::from(&sk).into()
        }
        _ => unreachable!(),
    };
    assert_eq!(expected.to_bytes(), bytes, "pinned SDK fixed base {name}");
    emit(&format!("base-{name}"), "base", name, "-", &witness(expected));
    expected
}

#[derive(Clone, Copy)]
struct Row {
    cv: Word,
    nf: Word,
    rk: Word,
    cmx: Word,
    epk: Word,
    tag: u8,
}

struct Bundle<'a> {
    rows: &'a [Row],
    flags: u8,
    balance: i64,
    anchor: Word,
}

impl Bundle<'_> {
    fn append(&self, out: &mut Vec<u8>) {
        out.push(self.rows.len().try_into().unwrap());
        for row in self.rows {
            for field in [row.cv, row.nf, row.rk, row.cmx, row.epk] { out.extend(field); }
            out.extend([row.tag; 660]);
        }
        out.push(self.flags);
        out.extend(self.balance.to_le_bytes());
        out.extend(self.anchor);
        // Opaque payloads deliberately not claimed as proofs/signatures.
        out.extend([2, 0xab, 0xcd]);
        for row in self.rows { out.extend([row.tag; 64]); }
        out.extend([0xba; 64]);
    }

    fn observation(&self, restriction: Option<bool>) -> String {
        let cvs: Vec<_> = self.rows.iter().map(|r| r.cv).collect();
        let mut output = hex(&key(&cvs, self.balance));
        for row in self.rows {
            let (cvx, cvy) = coordinates(pallas::Point::from_bytes(&row.cv).unwrap());
            let (rkx, rky) = coordinates(pallas::Point::from_bytes(&row.rk).unwrap());
            let instance = [self.anchor, cvx, cvy, row.nf, rkx, rky, row.cmx,
                small(self.flags & 1), small((self.flags >> 1) & 1)];
            let fields = instance.into_iter().chain(restriction.into_iter().map(|b| small(b as u8)))
                .map(|w| hex(&w)).collect::<Vec<_>>().join(",");
            output.push_str(&format!("|{fields}/{}/{:02x}", hex(&row.epk), row.tag));
        }
        output
    }
}

fn v5(bundle: &Bundle<'_>) -> Vec<u8> {
    let mut bytes = vec![5, 0, 0, 128, 10, 39, 167, 38, 180, 208, 214, 194,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    bundle.append(&mut bytes);
    bytes
}

fn v6(orchard: &Bundle<'_>, ironwood: &Bundle<'_>) -> Vec<u8> {
    let mut bytes = vec![6, 0, 0, 128, 152, 182, 132, 216, 91, 22, 165, 55,
        16, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0];
    orchard.append(&mut bytes);
    ironwood.append(&mut bytes);
    bytes
}

fn plan_cases(v: Word, r: Word, g: Word, q: Word, q_minus: Word, sign_only: Word) {
    let first = Row { cv: ZERO, nf: small(11), rk: g, cmx: q_minus, epk: r, tag: 0x31 };
    let second = Row { cv: v, nf: small(13), rk: r, cmx: small(19), epk: g, tag: 0x82 };
    let anchor = small(27);
    for (id, row, anchor, flags, balance, refusal) in [
        ("role-identity-cv", first, anchor, 3, 0, None),
        ("role-spend-identity", Row { rk: ZERO, ..first }, anchor, 2, 0, Some("identity:spend")),
        ("role-ephemeral-identity", Row { epk: ZERO, ..first }, anchor, 1, 0, Some("identity:ephemeral")),
        ("role-cv-sign-only", Row { cv: sign_only, ..first }, anchor, 3, 0, Some("point:cv")),
        ("role-spend-nonsquare", Row { rk: small(2), ..first }, anchor, 3, 0, Some("point:spend")),
        ("role-ephemeral-x-at-q", Row { epk: q, ..first }, anchor, 3, 0, Some("point:ephemeral")),
        ("role-anchor-at-q", first, q, 3, 0, Some("field:anchor")),
        ("role-nullifier-at-q", Row { nf: q, ..first }, anchor, 3, 0, Some("field:nullifier")),
        ("role-cmx-at-q", Row { cmx: q, ..first }, anchor, 3, 0, Some("field:cmx")),
        ("role-nonzero-cv", second, anchor, 1, 0, None),
        ("role-raw-min-balance", second, anchor, 1, i64::MIN, None),
        ("role-raw-max-balance", second, anchor, 1, i64::MAX, None),
    ] {
        let bundle = Bundle { rows: &[row], flags, balance, anchor };
        let output = refusal.map_or_else(|| bundle.observation(None), str::to_owned);
        emit(id, "plan5", &hex(&v5(&bundle)), "-", &output);
    }

    let orchard = Bundle { rows: &[first, second, second], flags: 2, balance: 3, anchor };
    let third = Row { cv: r, ..second };
    let ironwood = Bundle { rows: &[third], flags: 6, balance: -4, anchor: small(28) };
    let wire = hex(&v6(&orchard, &ironwood));
    emit("fold-v6-orchard", "plan6-orchard", &wire, "-", &orchard.observation(Some(true)));
    emit("fold-v6-ironwood", "plan6-ironwood", &wire, "-", &ironwood.observation(Some(false)));

    // Historical contextual bound is distinct from the I64 wire/plan domain.
    let max_money = 2_100_000_000_000_000i64;
    for (id, balance, allowed) in [
        ("money-in-range", 3, true), ("money-max", max_money, true), ("money-min", -max_money, true),
        ("money-above-max", max_money + 1, false), ("money-below-min", -max_money - 1, false),
        ("money-i64-max", i64::MAX, false), ("money-i64-min", i64::MIN, false),
    ] {
        emit(id, "money", &balance.to_string(), &max_money.to_string(), if allowed { "ok" } else { "refused" });
    }
}

fn main() {
    let value = basepoint("value", "z.cash:Orchard-cv", b"v");
    let randomness = basepoint("randomness", "z.cash:Orchard-cv", b"r");
    let spend = basepoint("spend", "z.cash:Orchard", b"G");
    let v = value.to_bytes();
    let r = randomness.to_bytes();
    let g = spend.to_bytes();
    let q: Word = le(Q).try_into().unwrap();
    let order: Word = le(R).try_into().unwrap();
    let (mut q_minus, mut q_plus, mut order_minus, mut order_plus) = (q, q, order, order);
    q_minus[0] -= 1;
    q_plus[0] += 1;
    order_minus[0] -= 1;
    order_plus[0] += 1;
    let mut sign_only = ZERO;
    sign_only[31] = 128;
    let mut odd_at_limit = q_minus;
    odd_at_limit[31] |= 128;
    let mut high_with_sign = q_plus;
    high_with_sign[31] |= 128;
    let mut endian = ZERO;
    endian[..4].copy_from_slice(&[0x01, 0x23, 0x45, 0x67]);
    endian[31] = 0x0d;
    let mut long_v = v.to_vec();
    long_v.push(0);
    let mut long_field = endian.to_vec();
    long_field.push(0);
    for (id, bytes) in [
        ("field-zero", &ZERO[..]), ("field-one", &small(1)), ("field-endian", &endian),
        ("field-q-minus-one", &q_minus), ("field-q", &q), ("field-q-plus-one", &q_plus),
        ("field-r-minus-one", &order_minus), ("field-r", &order), ("field-u256-max", &[255; 32]),
        ("field-empty", &[]), ("field-width-31", &endian[..31]), ("field-width-33", &long_field),
    ] { field(id, bytes); }
    for (id, bytes) in [
        ("point-zero", &ZERO[..]), ("point-sign-only", &sign_only),
        ("point-even-y-at-q-minus-one", &q_minus), ("point-odd-y-at-q-minus-one", &odd_at_limit),
        ("point-x-at-q", &q), ("point-x-above-q", &q_plus), ("point-odd-x-above-q", &high_with_sign),
        ("point-nonsquare", &small(2)), ("point-x-one", &small(1)), ("point-u256-max", &[255; 32]),
        ("point-value", &v), ("point-randomness", &r), ("point-spend", &g),
        ("point-empty", &[]), ("point-width-31", &v[..31]), ("point-width-33", &long_v),
    ] { point(id, bytes); }
    let id = pallas::Point::identity();
    add("add-left-identity", id, value);
    add("add-right-identity", randomness, id);
    add("add-inverse", value, -value);
    add("add-doubling", spend, spend);
    add("add-general", value, randomness);
    add("add-general-reversed", randomness, value);
    add("add-general-negative", -value, randomness);
    emit("neg-identity", "neg", &hex(&ZERO), "-", &witness(-id));
    emit("neg-odd", "neg", &hex(&g), "-", &witness(-spend));
    emit("neg-even", "neg", &hex(&v), "-", &witness(-value));

    let max_255 = le("7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff");
    for (case, negative, mag) in [
        ("scale-zero", false, &[0][..]), ("scale-one", false, &[1]),
        ("scale-neg-one", true, &[1]), ("scale-two", false, &[2]),
        ("scale-r-minus-one", false, &order_minus), ("scale-r", false, &order),
        ("scale-r-plus-one", false, &order_plus), ("scale-neg-r", true, &order),
        ("scale-neg-r-minus-one", true, &order_plus), ("scale-neg-r-plus-one", true, &order_minus),
        ("scale-q", false, &q), ("scale-max-255", false, &max_255),
    ] { scale(case, "scale", value, negative, mag); }
    scale("scale-identity", "scale", id, false, &order_minus);
    scale("bits-r-plus-one", "bits", spend, false, &order_plus);
    scale("bits-max-255", "bits", spend, false, &max_255);
    scale("lift-field-q-minus-one", "lift", spend, false, &q_minus);

    fold("fold-empty", &[], 0);
    fold("fold-one", &[v], 0);
    fold("fold-positive", &[r], 7);
    fold("fold-negative", &[r], -7);
    fold("fold-multiple", &[r, v, g], 0);
    fold("fold-without-first", &[v, g], 0);
    fold("fold-with-extra-first", &[r, v, g, r], 0);
    fold("fold-repeated", &[v, g, v], 0);
    fold("fold-cancel-inverses", &[v, (-value).to_bytes()], 0);
    fold("fold-cancel-balance", &[v, v], 2);
    fold("fold-different-residual", &[v, v, (-randomness).to_bytes(), (-randomness).to_bytes()], 0);
    fold("fold-identity-cv", &[ZERO, r], 0);
    fold("fold-i64-min", &[v, v], i64::MIN);
    fold("fold-i64-max", &[v, r], i64::MAX);
    let limit = pallas::Scalar::from(1u64 << 63);
    let above_i64 = value + value - value * limit;
    emit("fold-i64-max-plus-one", "fold", &words_input(&[v, v]), "9223372036854775808", &hex(&above_i64.to_bytes()));
    emit("fold-beyond-i64", "fold", &hex(&r), &integer_hex(false, &order_plus),
        &hex(&(randomness - value * pallas::Scalar::from(1u64)).to_bytes()));
    assert!(bool::from(pallas::Scalar::from_repr(order_plus).is_none()));
    emit("fold-bad-second", "fold", &words_input(&[v, small(2), r]), "0", "none");
    emit("fold-short-second", "fold", &format!("{},{}", hex(&v), hex(&r[..31])), "0", "none");
    plan_cases(v, r, g, q, q_minus, sign_only);
}
