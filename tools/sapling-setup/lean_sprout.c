/* Opt-in GNU link wrappers for the pinned Lean compiler's generated ABI.
 * This object is linked only to sprout_setup_certificate. No function below
 * interprets matrix rows, selects files, or accepts setup/query/replay results. */
#include <lean/lean.h>
#include <blst.h>
#include <string.h>

#define FP(op) CAT(lp_zcashLean_EthLib_Cryptography_Bls_Fp_,op)
#define SUB(group) lp_zcashLean_EthLib_Cryptography_Bls_##group##_inSubgroup
#define ENCODE(group) lp_zcashLean_Zcash_Primitives_Groth16_KeyWire_encode##group
#define SHA lp_zcashLean_Zcash_Primitives_Sha256_Fips_Fast_sha256
#define BLAKE lp_zcashLean_Zcash_Primitives_Blake2b512_unpersonalized
#define CAT_(a,b) a##b
#define CAT(a,b) CAT_(a,b)
#define REAL(f) CAT(__real_,f)
#define WRAP(f) CAT(__wrap_,f)

_Static_assert(sizeof(blst_fp) == 48, "Lean Fp is six Montgomery u64 words");

/* Fp's proof and its single constructor are erased; the six stored limbs of
 * Words6 use the same radix 2^384, modulus and order as blst_fp. */
static blst_fp fp(b_lean_obj_arg a) {
    blst_fp f;
    for (size_t i = 0; i < 6; ++i)
        f.l[i] = lean_ctor_get_uint64(a, 8 * i);
    return f;
}

static lean_obj_res store_fp(const blst_fp *f, lean_obj_arg reuse) {
    if (!lean_is_exclusive(reuse)) {
        lean_dec(reuse);
        reuse = lean_alloc_ctor(0, 0, 48);
    }
    for (size_t i = 0; i < 6; ++i)
        lean_ctor_set_uint64(reuse, 8 * i, f->l[i]);
    return reuse;
}

/* Exact reduced Montgomery product, sum and difference on field operands.
 * Borrowing here matches the non-boxed entries in the pinned generated Fp.c. */
LEAN_EXPORT lean_obj_res WRAP(FP(mulWords))(lean_obj_arg a, lean_obj_arg b) {
    blst_fp x = fp(a), y = fp(b), z;
    blst_fp_mul(&z, &x, &y);
    lean_dec(a);
    return store_fp(&z, b);
}

#define FIELD_BINARY(name, fn)                                                      \
LEAN_EXPORT lean_obj_res WRAP(FP(name))(b_lean_obj_arg a, lean_obj_arg b) {          \
    blst_fp x = fp(a), y = fp(b), z;                                                \
    fn(&z, &x, &y);                                                               \
    return store_fp(&z, b);                                                        \
}                                                                                 \
LEAN_EXPORT lean_obj_res WRAP(FP(CAT(name,___boxed)))(lean_obj_arg a, lean_obj_arg b) { \
    lean_obj_res c = WRAP(FP(name))(a, b);                                         \
    lean_dec(a);                                                                 \
    return c;                                                                    \
}
FIELD_BINARY(addWords, blst_fp_add)
FIELD_BINARY(subWords, blst_fp_sub)

/* Lean Fp2 stores c0 followed by c1, unlike the big-endian wire order. */
static blst_fp2 fp2(b_lean_obj_arg a) {
    return (blst_fp2){{fp(lean_ctor_get(a, 0)), fp(lean_ctor_get(a, 1))}};
}
static blst_p1 p1(b_lean_obj_arg a) {
    return (blst_p1){fp(lean_ctor_get(a, 0)), fp(lean_ctor_get(a, 1)), fp(lean_ctor_get(a, 2))};
}
static blst_p2 p2(b_lean_obj_arg a) {
    return (blst_p2){fp2(lean_ctor_get(a, 0)), fp2(lean_ctor_get(a, 1)), fp2(lean_ctor_get(a, 2))};
}

/* For on-curve points, these predicates agree with Lean's endomorphism
 * checks (the identity is admitted). Off-curve inputs retain Lean's result. */
#define GROUP(number, group)                                                    \
extern uint8_t REAL(SUB(group))(lean_obj_arg);                                   \
LEAN_EXPORT uint8_t WRAP(SUB(group))(lean_obj_arg a) {                             \
    blst_p##number p = p##number(a);                                              \
    if (blst_p##number##_is_inf(&p)) { lean_dec(a); return 1; }                    \
    if (!blst_p##number##_on_curve(&p)) return REAL(SUB(group))(a);                \
    lean_dec(a);                                                                \
    return blst_p##number##_in_g##number(&p);                                     \
}
GROUP(1, G1)
GROUP(2, G2)

static lean_obj_res bytes(size_t width) {
    return lean_alloc_sarray(1, width, width);
}

/* Exact KeyWire encodings (including canonical infinity). Conversion is
 * affine x/z², y/z³ before encoding canonical big-endian field elements. */
LEAN_EXPORT lean_obj_res WRAP(ENCODE(G1))(lean_obj_arg a) {
    blst_p1 p = p1(a);
    lean_dec(a);
    lean_obj_res result = bytes(96);
    uint8_t *out = lean_sarray_cptr(result);
    if (blst_p1_is_inf(&p)) {
        memset(out, 0, 96);
        out[0] = 0x40;
    } else {
        blst_p1_affine q;
        blst_p1_to_affine(&q, &p);
        blst_bendian_from_fp(out, &q.x);
        blst_bendian_from_fp(out + 48, &q.y);
    }
    return result;
}

LEAN_EXPORT lean_obj_res WRAP(ENCODE(G2))(lean_obj_arg a) {
    blst_p2 p = p2(a);
    lean_dec(a);
    lean_obj_res result = bytes(192);
    uint8_t *out = lean_sarray_cptr(result);
    if (blst_p2_is_inf(&p)) {
        memset(out, 0, 192);
        out[0] = 0x40;
    } else {
        blst_p2_affine q;
        blst_p2_to_affine(&q, &p);
        blst_bendian_from_fp(out, &q.x.fp[1]);
        blst_bendian_from_fp(out + 48, &q.x.fp[0]);
        blst_bendian_from_fp(out + 96, &q.y.fp[1]);
        blst_bendian_from_fp(out + 144, &q.y.fp[0]);
    }
    return result;
}

extern void zpoon_setup_sha256(const uint8_t *, size_t, uint8_t *);
extern void zpoon_setup_blake2b512(const uint8_t *, size_t, uint8_t *);
#define HASH(name, fn, width)                                                       \
LEAN_EXPORT lean_obj_res WRAP(name)(lean_obj_arg a) {                                \
    lean_obj_res out = bytes(width);                                                \
    fn(lean_sarray_cptr(a), lean_sarray_size(a), lean_sarray_cptr(out));               \
    lean_dec(a);                                                                    \
    return out;                                                                     \
}
HASH(SHA, zpoon_setup_sha256, 32)
HASH(BLAKE, zpoon_setup_blake2b512, 64)

/* One paired equation only, without random weights or a combined verdict.
 * Cache Miller lines for repeated exact G2 arguments per Lean worker.
 * Comparing the whole canonical Montgomery XYZ tuple makes cache hits exact. */
typedef struct {
    blst_p2 point;
    blst_p2_affine affine;
    blst_fp6 lines[68];
    bool occupied, has_lines;
} g2_lines;
#define CACHE_SIZE 4
static _Thread_local g2_lines cache[CACHE_SIZE];
static _Thread_local size_t next_entry;

static void miller(blst_fp12 *out, const blst_p1 *p, const blst_p2 *q) {
    blst_p1_affine affine;
    blst_p1_to_affine(&affine, p);
    for (size_t i = 0; i < CACHE_SIZE; ++i) {
        g2_lines *entry = &cache[i];
        if (entry->occupied && memcmp(&entry->point, q, sizeof(*q)) == 0) {
            if (!entry->has_lines) {
                blst_precompute_lines(entry->lines, &entry->affine);
                entry->has_lines = true;
            }
            blst_miller_loop_lines(out, entry->lines, &affine);
            return;
        }
    }
    g2_lines *entry = &cache[next_entry];
    next_entry = (next_entry + 1) % CACHE_SIZE;
    entry->point = *q;
    entry->occupied = true;
    entry->has_lines = false;
    blst_p2_to_affine(&entry->affine, q);
    blst_miller_loop(out, &entry->affine, &affine);
}

LEAN_EXPORT uint8_t zpoon_sprout_setup_pair_eq(
    b_lean_obj_arg p, b_lean_obj_arg q, b_lean_obj_arg r, b_lean_obj_arg s,
    b_lean_obj_arg fallback) {
    (void)fallback;
    blst_p1 a = p1(p), c = p1(r);
    blst_p2 b = p2(q), d = p2(s);
    bool l = blst_p1_is_inf(&a) || blst_p2_is_inf(&b);
    bool rt = blst_p1_is_inf(&c) || blst_p2_is_inf(&d);
    if (l || rt) return l && rt;
    blst_fp12 lhs, rhs;
    miller(&lhs, &a, &b);
    miller(&rhs, &c, &d);
    return blst_fp12_finalverify(&lhs, &rhs);
}

/* Small ABI comparisons against the original compiled primitives. These
 * exercise the pinned layouts, argument ownership and output lengths; they
 * are not used in place of any certificate check. */
extern lean_obj_res REAL(FP(mulWords))(lean_obj_arg, lean_obj_arg);
extern lean_obj_res REAL(FP(addWords___boxed))(lean_obj_arg, lean_obj_arg);
extern lean_obj_res REAL(FP(subWords___boxed))(lean_obj_arg, lean_obj_arg);
extern lean_obj_res REAL(ENCODE(G1))(lean_obj_arg);
extern lean_obj_res REAL(ENCODE(G2))(lean_obj_arg);
extern lean_obj_res REAL(SHA)(lean_obj_arg);
extern lean_obj_res REAL(BLAKE)(lean_obj_arg);

typedef lean_obj_res (*binary_field)(lean_obj_arg, lean_obj_arg);
typedef lean_obj_res (*encode_bytes)(lean_obj_arg);

static bool check_field(binary_field native, binary_field lean, b_lean_obj_arg a, b_lean_obj_arg b) {
    lean_inc_n(a, 2);
    lean_inc_n(b, 2);
    lean_obj_res x = native(a, b), y = lean(a, b);
    blst_fp nx = fp(x), ny = fp(y);
    lean_dec(x);
    lean_dec(y);
    return memcmp(&nx, &ny, sizeof(nx)) == 0;
}

static bool check_bytes(encode_bytes native, encode_bytes lean, b_lean_obj_arg a) {
    lean_inc_n(a, 2);
    lean_obj_res x = native(a), y = lean(a);
    size_t n = lean_sarray_size(x);
    bool same = n == lean_sarray_size(y) &&
        memcmp(lean_sarray_cptr(x), lean_sarray_cptr(y), n) == 0;
    lean_dec(x);
    lean_dec(y);
    return same;
}

LEAN_EXPORT uint8_t zpoon_sprout_setup_abi_controls(
    b_lean_obj_arg p, b_lean_obj_arg q, b_lean_obj_arg sample) {
    b_lean_obj_arg x = lean_ctor_get(p, 0), y = lean_ctor_get(p, 1);
    lean_inc_n(p, 2);
    lean_inc_n(q, 2);
    uint8_t p_native = WRAP(SUB(G1))(p), p_lean = REAL(SUB(G1))(p);
    uint8_t q_native = WRAP(SUB(G2))(q), q_lean = REAL(SUB(G2))(q);
    return p_native && p_native == p_lean && q_native && q_native == q_lean &&
        check_field(WRAP(FP(mulWords)), REAL(FP(mulWords)), x, y) &&
        check_field(WRAP(FP(addWords___boxed)), REAL(FP(addWords___boxed)), x, y) &&
        check_field(WRAP(FP(subWords___boxed)), REAL(FP(subWords___boxed)), x, y) &&
        check_bytes(WRAP(ENCODE(G1)), REAL(ENCODE(G1)), p) &&
        check_bytes(WRAP(ENCODE(G2)), REAL(ENCODE(G2)), q) &&
        check_bytes(WRAP(SHA), REAL(SHA), sample) &&
        check_bytes(WRAP(BLAKE), REAL(BLAKE), sample);
}
