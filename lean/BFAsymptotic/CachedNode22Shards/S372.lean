import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5208 : block 5208 = true := by decide +kernel
private theorem block_5209 : block 5209 = true := by decide +kernel
private theorem block_5210 : block 5210 = true := by decide +kernel
private theorem block_5211 : block 5211 = true := by decide +kernel
private theorem block_5212 : block 5212 = true := by decide +kernel
private theorem block_5213 : block 5213 = true := by decide +kernel
private theorem block_5214 : block 5214 = true := by decide +kernel
private theorem block_5215 : block 5215 = true := by decide +kernel
private theorem block_5216 : block 5216 = true := by decide +kernel
private theorem block_5217 : block 5217 = true := by decide +kernel
private theorem block_5218 : block 5218 = true := by decide +kernel
private theorem block_5219 : block 5219 = true := by decide +kernel
private theorem block_5220 : block 5220 = true := by decide +kernel
private theorem block_5221 : block 5221 = true := by decide +kernel

theorem checked_S372 (b : ℕ) (hl : 5208 ≤ b) (hh : b < 5222) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5208 ∨ b = 5209 ∨ b = 5210 ∨ b = 5211 ∨ b = 5212 ∨ b = 5213 ∨ b = 5214 ∨ b = 5215 ∨ b = 5216 ∨ b = 5217 ∨ b = 5218 ∨ b = 5219 ∨ b = 5220 ∨ b = 5221 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5208
  · exact block_5209
  · exact block_5210
  · exact block_5211
  · exact block_5212
  · exact block_5213
  · exact block_5214
  · exact block_5215
  · exact block_5216
  · exact block_5217
  · exact block_5218
  · exact block_5219
  · exact block_5220
  · exact block_5221

end BFAsymptotic.ExactNode.CachedNode22
