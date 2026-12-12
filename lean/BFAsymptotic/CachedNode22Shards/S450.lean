import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6300 : block 6300 = true := by decide +kernel
private theorem block_6301 : block 6301 = true := by decide +kernel
private theorem block_6302 : block 6302 = true := by decide +kernel
private theorem block_6303 : block 6303 = true := by decide +kernel
private theorem block_6304 : block 6304 = true := by decide +kernel
private theorem block_6305 : block 6305 = true := by decide +kernel
private theorem block_6306 : block 6306 = true := by decide +kernel
private theorem block_6307 : block 6307 = true := by decide +kernel
private theorem block_6308 : block 6308 = true := by decide +kernel
private theorem block_6309 : block 6309 = true := by decide +kernel
private theorem block_6310 : block 6310 = true := by decide +kernel
private theorem block_6311 : block 6311 = true := by decide +kernel
private theorem block_6312 : block 6312 = true := by decide +kernel
private theorem block_6313 : block 6313 = true := by decide +kernel

theorem checked_S450 (b : ℕ) (hl : 6300 ≤ b) (hh : b < 6314) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6300 ∨ b = 6301 ∨ b = 6302 ∨ b = 6303 ∨ b = 6304 ∨ b = 6305 ∨ b = 6306 ∨ b = 6307 ∨ b = 6308 ∨ b = 6309 ∨ b = 6310 ∨ b = 6311 ∨ b = 6312 ∨ b = 6313 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6300
  · exact block_6301
  · exact block_6302
  · exact block_6303
  · exact block_6304
  · exact block_6305
  · exact block_6306
  · exact block_6307
  · exact block_6308
  · exact block_6309
  · exact block_6310
  · exact block_6311
  · exact block_6312
  · exact block_6313

end BFAsymptotic.ExactNode.CachedNode22
