#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>

extern uint8_t zpoon_setup_pair_eq_bytes(const uint8_t *packed, size_t length);

/* The second, borrowed argument is the definitional implementation on the
 * Lean side. This optional compiled replacement deliberately never calls it. */
LEAN_EXPORT uint8_t zpoon_setup_pair_eq(b_lean_obj_arg packed,
                                       b_lean_obj_arg logical_fallback) {
    (void)logical_fallback;
    return zpoon_setup_pair_eq_bytes(lean_sarray_cptr(packed),
                                     lean_sarray_size(packed));
}
