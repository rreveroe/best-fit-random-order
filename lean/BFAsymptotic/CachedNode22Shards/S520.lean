import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7280 : block 7280 = true := by decide +kernel
private theorem block_7281 : block 7281 = true := by decide +kernel
private theorem block_7282 : block 7282 = true := by decide +kernel
private theorem block_7283 : block 7283 = true := by decide +kernel
private theorem block_7284 : block 7284 = true := by decide +kernel
private theorem block_7285 : block 7285 = true := by decide +kernel
private theorem block_7286 : block 7286 = true := by decide +kernel
private theorem block_7287 : block 7287 = true := by decide +kernel
private theorem block_7288 : block 7288 = true := by decide +kernel
private theorem block_7289 : block 7289 = true := by decide +kernel
private theorem block_7290 : block 7290 = true := by decide +kernel
private theorem block_7291 : block 7291 = true := by decide +kernel
private theorem block_7292 : block 7292 = true := by decide +kernel
private theorem block_7293 : block 7293 = true := by decide +kernel

theorem checked_S520 (b : ℕ) (hl : 7280 ≤ b) (hh : b < 7294) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7280 ∨ b = 7281 ∨ b = 7282 ∨ b = 7283 ∨ b = 7284 ∨ b = 7285 ∨ b = 7286 ∨ b = 7287 ∨ b = 7288 ∨ b = 7289 ∨ b = 7290 ∨ b = 7291 ∨ b = 7292 ∨ b = 7293 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7280
  · exact block_7281
  · exact block_7282
  · exact block_7283
  · exact block_7284
  · exact block_7285
  · exact block_7286
  · exact block_7287
  · exact block_7288
  · exact block_7289
  · exact block_7290
  · exact block_7291
  · exact block_7292
  · exact block_7293

end BFAsymptotic.ExactNode.CachedNode22
