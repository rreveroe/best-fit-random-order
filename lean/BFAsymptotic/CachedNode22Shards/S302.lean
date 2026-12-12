import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4228 : block 4228 = true := by decide +kernel
private theorem block_4229 : block 4229 = true := by decide +kernel
private theorem block_4230 : block 4230 = true := by decide +kernel
private theorem block_4231 : block 4231 = true := by decide +kernel
private theorem block_4232 : block 4232 = true := by decide +kernel
private theorem block_4233 : block 4233 = true := by decide +kernel
private theorem block_4234 : block 4234 = true := by decide +kernel
private theorem block_4235 : block 4235 = true := by decide +kernel
private theorem block_4236 : block 4236 = true := by decide +kernel
private theorem block_4237 : block 4237 = true := by decide +kernel
private theorem block_4238 : block 4238 = true := by decide +kernel
private theorem block_4239 : block 4239 = true := by decide +kernel
private theorem block_4240 : block 4240 = true := by decide +kernel
private theorem block_4241 : block 4241 = true := by decide +kernel

theorem checked_S302 (b : ℕ) (hl : 4228 ≤ b) (hh : b < 4242) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4228 ∨ b = 4229 ∨ b = 4230 ∨ b = 4231 ∨ b = 4232 ∨ b = 4233 ∨ b = 4234 ∨ b = 4235 ∨ b = 4236 ∨ b = 4237 ∨ b = 4238 ∨ b = 4239 ∨ b = 4240 ∨ b = 4241 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4228
  · exact block_4229
  · exact block_4230
  · exact block_4231
  · exact block_4232
  · exact block_4233
  · exact block_4234
  · exact block_4235
  · exact block_4236
  · exact block_4237
  · exact block_4238
  · exact block_4239
  · exact block_4240
  · exact block_4241

end BFAsymptotic.ExactNode.CachedNode22
