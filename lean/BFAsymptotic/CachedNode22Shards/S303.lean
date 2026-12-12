import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4242 : block 4242 = true := by decide +kernel
private theorem block_4243 : block 4243 = true := by decide +kernel
private theorem block_4244 : block 4244 = true := by decide +kernel
private theorem block_4245 : block 4245 = true := by decide +kernel
private theorem block_4246 : block 4246 = true := by decide +kernel
private theorem block_4247 : block 4247 = true := by decide +kernel
private theorem block_4248 : block 4248 = true := by decide +kernel
private theorem block_4249 : block 4249 = true := by decide +kernel
private theorem block_4250 : block 4250 = true := by decide +kernel
private theorem block_4251 : block 4251 = true := by decide +kernel
private theorem block_4252 : block 4252 = true := by decide +kernel
private theorem block_4253 : block 4253 = true := by decide +kernel
private theorem block_4254 : block 4254 = true := by decide +kernel
private theorem block_4255 : block 4255 = true := by decide +kernel

theorem checked_S303 (b : ℕ) (hl : 4242 ≤ b) (hh : b < 4256) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4242 ∨ b = 4243 ∨ b = 4244 ∨ b = 4245 ∨ b = 4246 ∨ b = 4247 ∨ b = 4248 ∨ b = 4249 ∨ b = 4250 ∨ b = 4251 ∨ b = 4252 ∨ b = 4253 ∨ b = 4254 ∨ b = 4255 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4242
  · exact block_4243
  · exact block_4244
  · exact block_4245
  · exact block_4246
  · exact block_4247
  · exact block_4248
  · exact block_4249
  · exact block_4250
  · exact block_4251
  · exact block_4252
  · exact block_4253
  · exact block_4254
  · exact block_4255

end BFAsymptotic.ExactNode.CachedNode22
