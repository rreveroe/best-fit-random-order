import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11256 : block 11256 = true := by decide +kernel
private theorem block_11257 : block 11257 = true := by decide +kernel
private theorem block_11258 : block 11258 = true := by decide +kernel
private theorem block_11259 : block 11259 = true := by decide +kernel
private theorem block_11260 : block 11260 = true := by decide +kernel
private theorem block_11261 : block 11261 = true := by decide +kernel
private theorem block_11262 : block 11262 = true := by decide +kernel
private theorem block_11263 : block 11263 = true := by decide +kernel
private theorem block_11264 : block 11264 = true := by decide +kernel
private theorem block_11265 : block 11265 = true := by decide +kernel
private theorem block_11266 : block 11266 = true := by decide +kernel
private theorem block_11267 : block 11267 = true := by decide +kernel
private theorem block_11268 : block 11268 = true := by decide +kernel
private theorem block_11269 : block 11269 = true := by decide +kernel

theorem checked_S804 (b : ℕ) (hl : 11256 ≤ b) (hh : b < 11270) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11256 ∨ b = 11257 ∨ b = 11258 ∨ b = 11259 ∨ b = 11260 ∨ b = 11261 ∨ b = 11262 ∨ b = 11263 ∨ b = 11264 ∨ b = 11265 ∨ b = 11266 ∨ b = 11267 ∨ b = 11268 ∨ b = 11269 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11256
  · exact block_11257
  · exact block_11258
  · exact block_11259
  · exact block_11260
  · exact block_11261
  · exact block_11262
  · exact block_11263
  · exact block_11264
  · exact block_11265
  · exact block_11266
  · exact block_11267
  · exact block_11268
  · exact block_11269

end BFAsymptotic.ExactNode.CachedNode22
