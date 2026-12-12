import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1253 : block 1253 = true := by decide +kernel
private theorem block_1254 : block 1254 = true := by decide +kernel
private theorem block_1255 : block 1255 = true := by decide +kernel
private theorem block_1256 : block 1256 = true := by decide +kernel
private theorem block_1257 : block 1257 = true := by decide +kernel
private theorem block_1258 : block 1258 = true := by decide +kernel
private theorem block_1259 : block 1259 = true := by decide +kernel

theorem checked_S179 (b : ℕ) (hl : 1253 ≤ b) (hh : b < 1260) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1253 ∨ b = 1254 ∨ b = 1255 ∨ b = 1256 ∨ b = 1257 ∨ b = 1258 ∨ b = 1259 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1253
  · exact block_1254
  · exact block_1255
  · exact block_1256
  · exact block_1257
  · exact block_1258
  · exact block_1259

end BFAsymptotic.ExactNode.CachedNode15Sorted
