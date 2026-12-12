import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4095 : block 4095 = true := by decide +kernel
private theorem block_4096 : block 4096 = true := by decide +kernel
private theorem block_4097 : block 4097 = true := by decide +kernel
private theorem block_4098 : block 4098 = true := by decide +kernel
private theorem block_4099 : block 4099 = true := by decide +kernel
private theorem block_4100 : block 4100 = true := by decide +kernel
private theorem block_4101 : block 4101 = true := by decide +kernel
private theorem block_4102 : block 4102 = true := by decide +kernel
private theorem block_4103 : block 4103 = true := by decide +kernel

theorem checked_S455 (b : ℕ) (hl : 4095 ≤ b) (hh : b < 4104) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4095 ∨ b = 4096 ∨ b = 4097 ∨ b = 4098 ∨ b = 4099 ∨ b = 4100 ∨ b = 4101 ∨ b = 4102 ∨ b = 4103 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4095
  · exact block_4096
  · exact block_4097
  · exact block_4098
  · exact block_4099
  · exact block_4100
  · exact block_4101
  · exact block_4102
  · exact block_4103

end BFAsymptotic.ExactNode.CachedNode16
