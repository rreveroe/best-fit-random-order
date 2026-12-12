import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2254 : block 2254 = true := by decide +kernel
private theorem block_2255 : block 2255 = true := by decide +kernel
private theorem block_2256 : block 2256 = true := by decide +kernel
private theorem block_2257 : block 2257 = true := by decide +kernel
private theorem block_2258 : block 2258 = true := by decide +kernel
private theorem block_2259 : block 2259 = true := by decide +kernel
private theorem block_2260 : block 2260 = true := by decide +kernel
private theorem block_2261 : block 2261 = true := by decide +kernel
private theorem block_2262 : block 2262 = true := by decide +kernel
private theorem block_2263 : block 2263 = true := by decide +kernel
private theorem block_2264 : block 2264 = true := by decide +kernel
private theorem block_2265 : block 2265 = true := by decide +kernel
private theorem block_2266 : block 2266 = true := by decide +kernel
private theorem block_2267 : block 2267 = true := by decide +kernel

theorem checked_S161 (b : ℕ) (hl : 2254 ≤ b) (hh : b < 2268) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2254 ∨ b = 2255 ∨ b = 2256 ∨ b = 2257 ∨ b = 2258 ∨ b = 2259 ∨ b = 2260 ∨ b = 2261 ∨ b = 2262 ∨ b = 2263 ∨ b = 2264 ∨ b = 2265 ∨ b = 2266 ∨ b = 2267 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2254
  · exact block_2255
  · exact block_2256
  · exact block_2257
  · exact block_2258
  · exact block_2259
  · exact block_2260
  · exact block_2261
  · exact block_2262
  · exact block_2263
  · exact block_2264
  · exact block_2265
  · exact block_2266
  · exact block_2267

end BFAsymptotic.ExactNode.CachedNode22
