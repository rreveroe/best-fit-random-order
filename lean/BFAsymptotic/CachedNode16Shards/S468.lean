import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4212 : block 4212 = true := by decide +kernel
private theorem block_4213 : block 4213 = true := by decide +kernel
private theorem block_4214 : block 4214 = true := by decide +kernel
private theorem block_4215 : block 4215 = true := by decide +kernel
private theorem block_4216 : block 4216 = true := by decide +kernel
private theorem block_4217 : block 4217 = true := by decide +kernel
private theorem block_4218 : block 4218 = true := by decide +kernel
private theorem block_4219 : block 4219 = true := by decide +kernel
private theorem block_4220 : block 4220 = true := by decide +kernel

theorem checked_S468 (b : ℕ) (hl : 4212 ≤ b) (hh : b < 4221) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4212 ∨ b = 4213 ∨ b = 4214 ∨ b = 4215 ∨ b = 4216 ∨ b = 4217 ∨ b = 4218 ∨ b = 4219 ∨ b = 4220 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4212
  · exact block_4213
  · exact block_4214
  · exact block_4215
  · exact block_4216
  · exact block_4217
  · exact block_4218
  · exact block_4219
  · exact block_4220

end BFAsymptotic.ExactNode.CachedNode16
