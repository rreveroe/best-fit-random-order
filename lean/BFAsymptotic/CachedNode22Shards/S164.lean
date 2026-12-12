import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2296 : block 2296 = true := by decide +kernel
private theorem block_2297 : block 2297 = true := by decide +kernel
private theorem block_2298 : block 2298 = true := by decide +kernel
private theorem block_2299 : block 2299 = true := by decide +kernel
private theorem block_2300 : block 2300 = true := by decide +kernel
private theorem block_2301 : block 2301 = true := by decide +kernel
private theorem block_2302 : block 2302 = true := by decide +kernel
private theorem block_2303 : block 2303 = true := by decide +kernel
private theorem block_2304 : block 2304 = true := by decide +kernel
private theorem block_2305 : block 2305 = true := by decide +kernel
private theorem block_2306 : block 2306 = true := by decide +kernel
private theorem block_2307 : block 2307 = true := by decide +kernel
private theorem block_2308 : block 2308 = true := by decide +kernel
private theorem block_2309 : block 2309 = true := by decide +kernel

theorem checked_S164 (b : ℕ) (hl : 2296 ≤ b) (hh : b < 2310) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2296 ∨ b = 2297 ∨ b = 2298 ∨ b = 2299 ∨ b = 2300 ∨ b = 2301 ∨ b = 2302 ∨ b = 2303 ∨ b = 2304 ∨ b = 2305 ∨ b = 2306 ∨ b = 2307 ∨ b = 2308 ∨ b = 2309 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2296
  · exact block_2297
  · exact block_2298
  · exact block_2299
  · exact block_2300
  · exact block_2301
  · exact block_2302
  · exact block_2303
  · exact block_2304
  · exact block_2305
  · exact block_2306
  · exact block_2307
  · exact block_2308
  · exact block_2309

end BFAsymptotic.ExactNode.CachedNode22
