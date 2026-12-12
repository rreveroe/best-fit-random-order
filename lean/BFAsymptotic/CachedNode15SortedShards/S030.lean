import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_210 : block 210 = true := by decide +kernel
private theorem block_211 : block 211 = true := by decide +kernel
private theorem block_212 : block 212 = true := by decide +kernel
private theorem block_213 : block 213 = true := by decide +kernel
private theorem block_214 : block 214 = true := by decide +kernel
private theorem block_215 : block 215 = true := by decide +kernel
private theorem block_216 : block 216 = true := by decide +kernel

theorem checked_S030 (b : ℕ) (hl : 210 ≤ b) (hh : b < 217) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 210 ∨ b = 211 ∨ b = 212 ∨ b = 213 ∨ b = 214 ∨ b = 215 ∨ b = 216 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_210
  · exact block_211
  · exact block_212
  · exact block_213
  · exact block_214
  · exact block_215
  · exact block_216

end BFAsymptotic.ExactNode.CachedNode15Sorted
