import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4239 : block 4239 = true := by decide +kernel
private theorem block_4240 : block 4240 = true := by decide +kernel
private theorem block_4241 : block 4241 = true := by decide +kernel
private theorem block_4242 : block 4242 = true := by decide +kernel
private theorem block_4243 : block 4243 = true := by decide +kernel
private theorem block_4244 : block 4244 = true := by decide +kernel
private theorem block_4245 : block 4245 = true := by decide +kernel
private theorem block_4246 : block 4246 = true := by decide +kernel
private theorem block_4247 : block 4247 = true := by decide +kernel

theorem checked_S471 (b : ℕ) (hl : 4239 ≤ b) (hh : b < 4248) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4239 ∨ b = 4240 ∨ b = 4241 ∨ b = 4242 ∨ b = 4243 ∨ b = 4244 ∨ b = 4245 ∨ b = 4246 ∨ b = 4247 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4239
  · exact block_4240
  · exact block_4241
  · exact block_4242
  · exact block_4243
  · exact block_4244
  · exact block_4245
  · exact block_4246
  · exact block_4247

end BFAsymptotic.ExactNode.CachedNode16
