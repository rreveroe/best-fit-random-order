import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7196 : block 7196 = true := by decide +kernel
private theorem block_7197 : block 7197 = true := by decide +kernel
private theorem block_7198 : block 7198 = true := by decide +kernel
private theorem block_7199 : block 7199 = true := by decide +kernel
private theorem block_7200 : block 7200 = true := by decide +kernel
private theorem block_7201 : block 7201 = true := by decide +kernel
private theorem block_7202 : block 7202 = true := by decide +kernel
private theorem block_7203 : block 7203 = true := by decide +kernel
private theorem block_7204 : block 7204 = true := by decide +kernel
private theorem block_7205 : block 7205 = true := by decide +kernel
private theorem block_7206 : block 7206 = true := by decide +kernel
private theorem block_7207 : block 7207 = true := by decide +kernel
private theorem block_7208 : block 7208 = true := by decide +kernel
private theorem block_7209 : block 7209 = true := by decide +kernel

theorem checked_S514 (b : ℕ) (hl : 7196 ≤ b) (hh : b < 7210) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7196 ∨ b = 7197 ∨ b = 7198 ∨ b = 7199 ∨ b = 7200 ∨ b = 7201 ∨ b = 7202 ∨ b = 7203 ∨ b = 7204 ∨ b = 7205 ∨ b = 7206 ∨ b = 7207 ∨ b = 7208 ∨ b = 7209 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7196
  · exact block_7197
  · exact block_7198
  · exact block_7199
  · exact block_7200
  · exact block_7201
  · exact block_7202
  · exact block_7203
  · exact block_7204
  · exact block_7205
  · exact block_7206
  · exact block_7207
  · exact block_7208
  · exact block_7209

end BFAsymptotic.ExactNode.CachedNode22
