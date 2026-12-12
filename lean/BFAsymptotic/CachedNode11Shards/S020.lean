import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_200 : block 200 = true := by decide +kernel
private theorem block_201 : block 201 = true := by decide +kernel
private theorem block_202 : block 202 = true := by decide +kernel
private theorem block_203 : block 203 = true := by decide +kernel
private theorem block_204 : block 204 = true := by decide +kernel
private theorem block_205 : block 205 = true := by decide +kernel
private theorem block_206 : block 206 = true := by decide +kernel
private theorem block_207 : block 207 = true := by decide +kernel
private theorem block_208 : block 208 = true := by decide +kernel
private theorem block_209 : block 209 = true := by decide +kernel

theorem checked_S020 (b : ℕ) (hl : 200 ≤ b) (hh : b < 210) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 200 ∨ b = 201 ∨ b = 202 ∨ b = 203 ∨ b = 204 ∨ b = 205 ∨ b = 206 ∨ b = 207 ∨ b = 208 ∨ b = 209 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_200
  · exact block_201
  · exact block_202
  · exact block_203
  · exact block_204
  · exact block_205
  · exact block_206
  · exact block_207
  · exact block_208
  · exact block_209

end BFAsymptotic.ExactNode.CachedNode11
