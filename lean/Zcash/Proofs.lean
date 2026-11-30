import Zcash.Exec
import Zcash.Transaction.Proofs
import Zcash.Transaction.VersionWord.Proofs
import Zcash.Transaction.V1.SourceBytesProofs
import Zcash.Transaction.V1.ValueReadbackProofs
import Zcash.Transaction.V1.LocalityProofs
import Zcash.Transaction.EffectiveV2.SourceBytesProofs
import Zcash.Transaction.EffectiveV2.ValueReadbackProofs
import Zcash.Transaction.EffectiveV2.LocalityProofs
import Zcash.Transaction.EffectiveV2.LayoutProofs
import Zcash.Transaction.Legacy.ValueReadbackProofs
import Zcash.Validation.Historical.V1ProjectionProofs
import Zcash.Validation.Historical.V1BlockProjectionProofs
import Zcash.Block.V1.LocalityProofs
import Zcash.Block.V1.ValueProofs
import Zcash.Block.Legacy.LocalityProofs
import Zcash.Block.Legacy.ValueProofs
import Zcash.Validation.Historical.LegacyBlockProjectionProofs
import Zcash.Pools.Sprout.Wire.ValueReadbackProofs
import Zcash.Transaction.Transparent.Wire.ValueReadbackProofs
import Zcash.Transaction.ContextProofs
import Zcash.Encoding.Fields.Proofs
import Zcash.Encoding.Fields.CompositionProofs
import Zcash.Encoding.Words.Proofs
import Zcash.Accounting.Proofs
import Zcash.Accounting.OfflineProofs
import Zcash.Header.CompactProofs
import Zcash.Header.Historical.Proofs
import Zcash.Header.Offline.Proofs
import Zcash.Header.Wire.Proofs
import Zcash.Pools.Transparent.Proofs
import Zcash.Validation.Offline.Proofs
import Zcash.Chain.Historical.LedgerProofs
import Zcash.Chain.Historical.PublicReserve
import Zcash.Validation.Seeded.Proofs

/-! Kernel-checked domain and composed claims. The native assumptions are
explicit in the statements; ordinary imports print no diagnostics. -/
