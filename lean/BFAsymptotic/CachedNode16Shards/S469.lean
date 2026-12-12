import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4221 : block 4221 = true := by decide +kernel
private theorem block_4222 : block 4222 = true := by decide +kernel
private theorem block_4223 : block 4223 = true := by decide +kernel
private theorem block_4224 : block 4224 = true := by decide +kernel
private theorem block_4225 : block 4225 = true := by decide +kernel
private theorem block_4226 : block 4226 = true := by decide +kernel
private theorem block_4227 : block 4227 = true := by decide +kernel
private theorem block_4228 : block 4228 = true := by decide +kernel
private theorem block_4229 : block 4229 = true := by decide +kernel

theorem checked_S469 (b : ℕ) (hl : 4221 ≤ b) (hh : b < 4230) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4221 ∨ b = 4222 ∨ b = 4223 ∨ b = 4224 ∨ b = 4225 ∨ b = 4226 ∨ b = 4227 ∨ b = 4228 ∨ b = 4229 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4221
  · exact block_4222
  · exact block_4223
  · exact block_4224
  · exact block_4225
  · exact block_4226
  · exact block_4227
  · exact block_4228
  · exact block_4229

end BFAsymptotic.ExactNode.CachedNode16
