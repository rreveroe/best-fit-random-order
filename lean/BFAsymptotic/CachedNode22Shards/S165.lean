import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2310 : block 2310 = true := by decide +kernel
private theorem block_2311 : block 2311 = true := by decide +kernel
private theorem block_2312 : block 2312 = true := by decide +kernel
private theorem block_2313 : block 2313 = true := by decide +kernel
private theorem block_2314 : block 2314 = true := by decide +kernel
private theorem block_2315 : block 2315 = true := by decide +kernel
private theorem block_2316 : block 2316 = true := by decide +kernel
private theorem block_2317 : block 2317 = true := by decide +kernel
private theorem block_2318 : block 2318 = true := by decide +kernel
private theorem block_2319 : block 2319 = true := by decide +kernel
private theorem block_2320 : block 2320 = true := by decide +kernel
private theorem block_2321 : block 2321 = true := by decide +kernel
private theorem block_2322 : block 2322 = true := by decide +kernel
private theorem block_2323 : block 2323 = true := by decide +kernel

theorem checked_S165 (b : ℕ) (hl : 2310 ≤ b) (hh : b < 2324) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2310 ∨ b = 2311 ∨ b = 2312 ∨ b = 2313 ∨ b = 2314 ∨ b = 2315 ∨ b = 2316 ∨ b = 2317 ∨ b = 2318 ∨ b = 2319 ∨ b = 2320 ∨ b = 2321 ∨ b = 2322 ∨ b = 2323 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2310
  · exact block_2311
  · exact block_2312
  · exact block_2313
  · exact block_2314
  · exact block_2315
  · exact block_2316
  · exact block_2317
  · exact block_2318
  · exact block_2319
  · exact block_2320
  · exact block_2321
  · exact block_2322
  · exact block_2323

end BFAsymptotic.ExactNode.CachedNode22
