module

public import Zcash.Runtime.ReportSeries
public import Zcash.Runtime.ReportDocumentProofs
import all Zcash.Runtime.ReportSeries
import all Zcash.Runtime.ReportDocumentProofs
import all Zcash.Runtime.ReportRefinementMeasured

public section
namespace Zcash.Runtime.Report.Series
open Zcash.Runtime.ReportRefinement

/-- Logical fragments only. At runtime the producer executes `document`
with the supplied sink; it does not allocate this proof-side list. -/
def fragments : Series → List ByteArray
  | .empty => []
  | .bytes b => [b]
  | .seq x y => x.fragments ++ y.fragments
  | .later f => (f ()).fragments

/-- Any reached sink receives the same fragments in order. Even the sink's
continuation (the untouched suffix) is quantified, not supplied by a caller. -/
theorem law (series : Series) (cursor) : FragmentLaw cursor series.document series.fragments := by
  induction series with
  | empty => simpa only [document,fragments] using FragmentLaw.nil cursor
  | bytes b =>
    simp only [document,fragments]
    intro s suffix write ready step
    exact step s b [] ready
  | seq a b left right => simpa only [document,fragments] using left.append right
  | later f ih => simpa only [document,fragments] using ih ()

end Zcash.Runtime.Report.Series
