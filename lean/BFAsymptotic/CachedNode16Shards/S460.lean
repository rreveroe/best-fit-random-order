import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4140 : block 4140 = true := by decide +kernel
private theorem block_4141 : block 4141 = true := by decide +kernel
private theorem block_4142 : block 4142 = true := by decide +kernel
private theorem block_4143 : block 4143 = true := by decide +kernel
private theorem block_4144 : block 4144 = true := by decide +kernel
private theorem block_4145 : block 4145 = true := by decide +kernel
private theorem block_4146 : block 4146 = true := by decide +kernel
private theorem block_4147 : block 4147 = true := by decide +kernel
private theorem block_4148 : block 4148 = true := by decide +kernel

theorem checked_S460 (b : ℕ) (hl : 4140 ≤ b) (hh : b < 4149) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4140 ∨ b = 4141 ∨ b = 4142 ∨ b = 4143 ∨ b = 4144 ∨ b = 4145 ∨ b = 4146 ∨ b = 4147 ∨ b = 4148 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4140
  · exact block_4141
  · exact block_4142
  · exact block_4143
  · exact block_4144
  · exact block_4145
  · exact block_4146
  · exact block_4147
  · exact block_4148

end BFAsymptotic.ExactNode.CachedNode16
