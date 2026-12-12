import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4077 : block 4077 = true := by decide +kernel
private theorem block_4078 : block 4078 = true := by decide +kernel
private theorem block_4079 : block 4079 = true := by decide +kernel
private theorem block_4080 : block 4080 = true := by decide +kernel
private theorem block_4081 : block 4081 = true := by decide +kernel
private theorem block_4082 : block 4082 = true := by decide +kernel
private theorem block_4083 : block 4083 = true := by decide +kernel
private theorem block_4084 : block 4084 = true := by decide +kernel
private theorem block_4085 : block 4085 = true := by decide +kernel

theorem checked_S453 (b : ℕ) (hl : 4077 ≤ b) (hh : b < 4086) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4077 ∨ b = 4078 ∨ b = 4079 ∨ b = 4080 ∨ b = 4081 ∨ b = 4082 ∨ b = 4083 ∨ b = 4084 ∨ b = 4085 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4077
  · exact block_4078
  · exact block_4079
  · exact block_4080
  · exact block_4081
  · exact block_4082
  · exact block_4083
  · exact block_4084
  · exact block_4085

end BFAsymptotic.ExactNode.CachedNode16
