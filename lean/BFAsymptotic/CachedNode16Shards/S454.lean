import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4086 : block 4086 = true := by decide +kernel
private theorem block_4087 : block 4087 = true := by decide +kernel
private theorem block_4088 : block 4088 = true := by decide +kernel
private theorem block_4089 : block 4089 = true := by decide +kernel
private theorem block_4090 : block 4090 = true := by decide +kernel
private theorem block_4091 : block 4091 = true := by decide +kernel
private theorem block_4092 : block 4092 = true := by decide +kernel
private theorem block_4093 : block 4093 = true := by decide +kernel
private theorem block_4094 : block 4094 = true := by decide +kernel

theorem checked_S454 (b : ℕ) (hl : 4086 ≤ b) (hh : b < 4095) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4086 ∨ b = 4087 ∨ b = 4088 ∨ b = 4089 ∨ b = 4090 ∨ b = 4091 ∨ b = 4092 ∨ b = 4093 ∨ b = 4094 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4086
  · exact block_4087
  · exact block_4088
  · exact block_4089
  · exact block_4090
  · exact block_4091
  · exact block_4092
  · exact block_4093
  · exact block_4094

end BFAsymptotic.ExactNode.CachedNode16
