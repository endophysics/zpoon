module

import Zcash.Validation.Historical.ScriptHashesProofs

open Zcash.Primitives Zcash.Primitives.ScriptHash Zcash.Validation.Historical.ScriptHashes

#print axioms Ripemd160.K_from_square_roots
#print axioms Ripemd160.K'_from_cube_roots
#print axioms Ripemd160.r_groups_permute
#print axioms Ripemd160.r'_groups_permute
#print axioms Ripemd160.rol_toBitVec
#print axioms Ripemd160.step_left_toVars
#print axioms Ripemd160.step_right_toVars
#print axioms Ripemd160.compress_toBitVec
#print axioms Ripemd160.lengthBytes_digit
#print axioms Ripemd160.pad_eq_spec
#print axioms Ripemd160.digest_eq_spec
#print axioms Ripemd160.foldl_compress_toBitVec
#print axioms Ripemd160.hash_eq_spec
#print axioms Sha1.standardLength_iff
#print axioms Sha1.lengthBytes_digit
#print axioms Sha1.pad_bytes
#print axioms Sha1.pad_whole
#print axioms Sha1.schedule_first
#print axioms Sha1.schedule_later
#print axioms Sha1.digest_digit
#print axioms Sha256.hash_eq_model
#print axioms Sha256.double_eq_model
#print axioms ripemd160_eq_spec
#print axioms sha1_eq_spec
#print axioms stack_operand_domain
#print axioms primitives_verify
#print axioms primitives_hash
#print axioms primitives_with_verify
#print axioms hash160_eq_spec
#print axioms hash_eq_model
#print axioms hash_event_meaning_iff
#print axioms hash_meaning
