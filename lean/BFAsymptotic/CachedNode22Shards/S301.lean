import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4214 : block 4214 = true := by decide +kernel
private theorem block_4215 : block 4215 = true := by decide +kernel
private theorem block_4216 : block 4216 = true := by decide +kernel
private theorem block_4217 : block 4217 = true := by decide +kernel
private theorem block_4218 : block 4218 = true := by decide +kernel
private theorem block_4219 : block 4219 = true := by decide +kernel
private theorem block_4220 : block 4220 = true := by decide +kernel
private theorem block_4221 : block 4221 = true := by decide +kernel
private theorem block_4222 : block 4222 = true := by decide +kernel
private theorem block_4223 : block 4223 = true := by decide +kernel
private theorem block_4224 : block 4224 = true := by decide +kernel
private theorem block_4225 : block 4225 = true := by decide +kernel
private theorem block_4226 : block 4226 = true := by decide +kernel
private theorem block_4227 : block 4227 = true := by decide +kernel

theorem checked_S301 (b : ℕ) (hl : 4214 ≤ b) (hh : b < 4228) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4214 ∨ b = 4215 ∨ b = 4216 ∨ b = 4217 ∨ b = 4218 ∨ b = 4219 ∨ b = 4220 ∨ b = 4221 ∨ b = 4222 ∨ b = 4223 ∨ b = 4224 ∨ b = 4225 ∨ b = 4226 ∨ b = 4227 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4214
  · exact block_4215
  · exact block_4216
  · exact block_4217
  · exact block_4218
  · exact block_4219
  · exact block_4220
  · exact block_4221
  · exact block_4222
  · exact block_4223
  · exact block_4224
  · exact block_4225
  · exact block_4226
  · exact block_4227

end BFAsymptotic.ExactNode.CachedNode22
