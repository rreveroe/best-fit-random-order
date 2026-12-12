import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2304 : block 2304 = true := by decide +kernel
private theorem block_2305 : block 2305 = true := by decide +kernel
private theorem block_2306 : block 2306 = true := by decide +kernel
private theorem block_2307 : block 2307 = true := by decide +kernel
private theorem block_2308 : block 2308 = true := by decide +kernel
private theorem block_2309 : block 2309 = true := by decide +kernel
private theorem block_2310 : block 2310 = true := by decide +kernel
private theorem block_2311 : block 2311 = true := by decide +kernel
private theorem block_2312 : block 2312 = true := by decide +kernel

theorem checked_S256 (b : ℕ) (hl : 2304 ≤ b) (hh : b < 2313) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2304 ∨ b = 2305 ∨ b = 2306 ∨ b = 2307 ∨ b = 2308 ∨ b = 2309 ∨ b = 2310 ∨ b = 2311 ∨ b = 2312 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2304
  · exact block_2305
  · exact block_2306
  · exact block_2307
  · exact block_2308
  · exact block_2309
  · exact block_2310
  · exact block_2311
  · exact block_2312

end BFAsymptotic.ExactNode.CachedNode16
