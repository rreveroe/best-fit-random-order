import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2250 : block 2250 = true := by decide +kernel
private theorem block_2251 : block 2251 = true := by decide +kernel
private theorem block_2252 : block 2252 = true := by decide +kernel
private theorem block_2253 : block 2253 = true := by decide +kernel
private theorem block_2254 : block 2254 = true := by decide +kernel
private theorem block_2255 : block 2255 = true := by decide +kernel
private theorem block_2256 : block 2256 = true := by decide +kernel
private theorem block_2257 : block 2257 = true := by decide +kernel
private theorem block_2258 : block 2258 = true := by decide +kernel

theorem checked_S250 (b : ℕ) (hl : 2250 ≤ b) (hh : b < 2259) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2250 ∨ b = 2251 ∨ b = 2252 ∨ b = 2253 ∨ b = 2254 ∨ b = 2255 ∨ b = 2256 ∨ b = 2257 ∨ b = 2258 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2250
  · exact block_2251
  · exact block_2252
  · exact block_2253
  · exact block_2254
  · exact block_2255
  · exact block_2256
  · exact block_2257
  · exact block_2258

end BFAsymptotic.ExactNode.CachedNode16
