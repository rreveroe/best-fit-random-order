import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10038 : block 10038 = true := by decide +kernel
private theorem block_10039 : block 10039 = true := by decide +kernel
private theorem block_10040 : block 10040 = true := by decide +kernel
private theorem block_10041 : block 10041 = true := by decide +kernel
private theorem block_10042 : block 10042 = true := by decide +kernel
private theorem block_10043 : block 10043 = true := by decide +kernel
private theorem block_10044 : block 10044 = true := by decide +kernel
private theorem block_10045 : block 10045 = true := by decide +kernel
private theorem block_10046 : block 10046 = true := by decide +kernel
private theorem block_10047 : block 10047 = true := by decide +kernel
private theorem block_10048 : block 10048 = true := by decide +kernel
private theorem block_10049 : block 10049 = true := by decide +kernel
private theorem block_10050 : block 10050 = true := by decide +kernel
private theorem block_10051 : block 10051 = true := by decide +kernel

theorem checked_S717 (b : ℕ) (hl : 10038 ≤ b) (hh : b < 10052) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10038 ∨ b = 10039 ∨ b = 10040 ∨ b = 10041 ∨ b = 10042 ∨ b = 10043 ∨ b = 10044 ∨ b = 10045 ∨ b = 10046 ∨ b = 10047 ∨ b = 10048 ∨ b = 10049 ∨ b = 10050 ∨ b = 10051 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10038
  · exact block_10039
  · exact block_10040
  · exact block_10041
  · exact block_10042
  · exact block_10043
  · exact block_10044
  · exact block_10045
  · exact block_10046
  · exact block_10047
  · exact block_10048
  · exact block_10049
  · exact block_10050
  · exact block_10051

end BFAsymptotic.ExactNode.CachedNode22
