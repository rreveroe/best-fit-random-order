import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1246 : block 1246 = true := by decide +kernel
private theorem block_1247 : block 1247 = true := by decide +kernel
private theorem block_1248 : block 1248 = true := by decide +kernel
private theorem block_1249 : block 1249 = true := by decide +kernel
private theorem block_1250 : block 1250 = true := by decide +kernel
private theorem block_1251 : block 1251 = true := by decide +kernel
private theorem block_1252 : block 1252 = true := by decide +kernel

theorem checked_S178 (b : ℕ) (hl : 1246 ≤ b) (hh : b < 1253) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1246 ∨ b = 1247 ∨ b = 1248 ∨ b = 1249 ∨ b = 1250 ∨ b = 1251 ∨ b = 1252 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1246
  · exact block_1247
  · exact block_1248
  · exact block_1249
  · exact block_1250
  · exact block_1251
  · exact block_1252

end BFAsymptotic.ExactNode.CachedNode15Sorted
