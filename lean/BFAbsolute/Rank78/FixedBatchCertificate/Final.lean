import BFAbsolute.Rank78.FixedBatchCertificate.Small
import BFAbsolute.Rank78.FixedBatchCertificate.High

/- Generated untrusted numerals; these are not a verification receipt. -/
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

namespace BFAbsolute.Rank78
open BFAbsolute.Rank78.FixedBatch

theorem up_from_78 (k : ℕ) (hk : 78 ≤ k) : BFShared.Up k ≤ (29999 / 20000 : ℝ) :=
  FixedBatch.up_from_78_of_integer_tables
    BFAbsolute.Rank78.FixedBatchCertificate.small_sum BFAbsolute.Rank78.FixedBatchCertificate.high_sum
    BFAbsolute.Rank78.FixedBatchCertificate.small_bound BFAbsolute.Rank78.FixedBatchCertificate.high_bound k hk

#check up_from_78
#print axioms up_from_78

end BFAbsolute.Rank78
