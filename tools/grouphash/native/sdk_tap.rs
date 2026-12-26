//! Observation-only access to the locked SDK's private XMD and IsoPallas.

use alloc::vec::Vec;
use crate::{arithmetic::{CurveAffine, CurveExt}, hashtocurve, Ep, Fp, IsoEp};
use ff::Field;
use group::Group;

#[derive(Debug)]
pub struct Trace {
    pub dst: Vec<u8>,
    pub expanded: [[u8; 64]; 3],
    pub fields: [Fp; 2],
    pub mapped: [(Fp, Fp); 2],
    pub point: Ep,
}

fn swu(u: &Fp) -> IsoEp {
    hashtocurve::map_to_curve_simple_swu::<Fp, Ep, IsoEp>(u, Ep::THETA, Ep::Z)
}

fn coordinates(p: IsoEp) -> (Fp, Fp) {
    let a = p.to_affine_vartime();
    let c = a.coordinates().unwrap();
    (*c.x(), *c.y())
}

pub fn map(u: &Fp) -> (Fp, Fp) {
    coordinates(swu(u))
}

fn isogeny(p: &IsoEp) -> Ep {
    hashtocurve::iso_map::<Fp, Ep, IsoEp>(p, &Ep::ISOGENY_CONSTANTS)
}

pub fn combine(left: Option<(Fp, Fp)>, right: Option<(Fp, Fp)>) -> (Ep, Ep) {
    let point = |p| match p {
        Some((x, y)) => IsoEp::new_jacobian(x, y, Fp::ONE).unwrap(),
        None => IsoEp::identity(),
    };
    let (a, b) = (point(left), point(right));
    (isogeny(&(a + b)), isogeny(&a) + isogeny(&b))
}

pub fn trace(domain: &[u8], message: &[u8]) -> Trace {
    let mut fields = [Fp::ZERO; 2];
    let (dst, expanded) = hashtocurve::hash_to_field_bytes(Ep::CURVE_ID, domain, message, &mut fields);
    let points = fields.each_ref().map(swu);
    let point = isogeny(&(points[0] + points[1]));
    let mapped = points.map(coordinates);
    Trace { dst, expanded, fields, mapped, point }
}
