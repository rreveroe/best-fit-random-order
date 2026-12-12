import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7308 : block 7308 = true := by decide +kernel
private theorem block_7309 : block 7309 = true := by decide +kernel
private theorem block_7310 : block 7310 = true := by decide +kernel
private theorem block_7311 : block 7311 = true := by decide +kernel
private theorem block_7312 : block 7312 = true := by decide +kernel
private theorem block_7313 : block 7313 = true := by decide +kernel
private theorem block_7314 : block 7314 = true := by decide +kernel
private theorem block_7315 : block 7315 = true := by decide +kernel
private theorem block_7316 : block 7316 = true := by decide +kernel
private theorem block_7317 : block 7317 = true := by decide +kernel
private theorem block_7318 : block 7318 = true := by decide +kernel
private theorem block_7319 : block 7319 = true := by decide +kernel
private theorem block_7320 : block 7320 = true := by decide +kernel
private theorem block_7321 : block 7321 = true := by decide +kernel

theorem checked_S522 (b : ℕ) (hl : 7308 ≤ b) (hh : b < 7322) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7308 ∨ b = 7309 ∨ b = 7310 ∨ b = 7311 ∨ b = 7312 ∨ b = 7313 ∨ b = 7314 ∨ b = 7315 ∨ b = 7316 ∨ b = 7317 ∨ b = 7318 ∨ b = 7319 ∨ b = 7320 ∨ b = 7321 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7308
  · exact block_7309
  · exact block_7310
  · exact block_7311
  · exact block_7312
  · exact block_7313
  · exact block_7314
  · exact block_7315
  · exact block_7316
  · exact block_7317
  · exact block_7318
  · exact block_7319
  · exact block_7320
  · exact block_7321

end BFAsymptotic.ExactNode.CachedNode22
