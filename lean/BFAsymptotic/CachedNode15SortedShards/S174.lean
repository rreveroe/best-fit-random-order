import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1218 : block 1218 = true := by decide +kernel
private theorem block_1219 : block 1219 = true := by decide +kernel
private theorem block_1220 : block 1220 = true := by decide +kernel
private theorem block_1221 : block 1221 = true := by decide +kernel
private theorem block_1222 : block 1222 = true := by decide +kernel
private theorem block_1223 : block 1223 = true := by decide +kernel
private theorem block_1224 : block 1224 = true := by decide +kernel

theorem checked_S174 (b : ℕ) (hl : 1218 ≤ b) (hh : b < 1225) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1218 ∨ b = 1219 ∨ b = 1220 ∨ b = 1221 ∨ b = 1222 ∨ b = 1223 ∨ b = 1224 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1218
  · exact block_1219
  · exact block_1220
  · exact block_1221
  · exact block_1222
  · exact block_1223
  · exact block_1224

end BFAsymptotic.ExactNode.CachedNode15Sorted
