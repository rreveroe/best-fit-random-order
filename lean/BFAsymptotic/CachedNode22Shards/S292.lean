import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4088 : block 4088 = true := by decide +kernel
private theorem block_4089 : block 4089 = true := by decide +kernel
private theorem block_4090 : block 4090 = true := by decide +kernel
private theorem block_4091 : block 4091 = true := by decide +kernel
private theorem block_4092 : block 4092 = true := by decide +kernel
private theorem block_4093 : block 4093 = true := by decide +kernel
private theorem block_4094 : block 4094 = true := by decide +kernel
private theorem block_4095 : block 4095 = true := by decide +kernel
private theorem block_4096 : block 4096 = true := by decide +kernel
private theorem block_4097 : block 4097 = true := by decide +kernel
private theorem block_4098 : block 4098 = true := by decide +kernel
private theorem block_4099 : block 4099 = true := by decide +kernel
private theorem block_4100 : block 4100 = true := by decide +kernel
private theorem block_4101 : block 4101 = true := by decide +kernel

theorem checked_S292 (b : ℕ) (hl : 4088 ≤ b) (hh : b < 4102) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4088 ∨ b = 4089 ∨ b = 4090 ∨ b = 4091 ∨ b = 4092 ∨ b = 4093 ∨ b = 4094 ∨ b = 4095 ∨ b = 4096 ∨ b = 4097 ∨ b = 4098 ∨ b = 4099 ∨ b = 4100 ∨ b = 4101 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4088
  · exact block_4089
  · exact block_4090
  · exact block_4091
  · exact block_4092
  · exact block_4093
  · exact block_4094
  · exact block_4095
  · exact block_4096
  · exact block_4097
  · exact block_4098
  · exact block_4099
  · exact block_4100
  · exact block_4101

end BFAsymptotic.ExactNode.CachedNode22
