import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9086 : block 9086 = true := by decide +kernel
private theorem block_9087 : block 9087 = true := by decide +kernel
private theorem block_9088 : block 9088 = true := by decide +kernel
private theorem block_9089 : block 9089 = true := by decide +kernel
private theorem block_9090 : block 9090 = true := by decide +kernel
private theorem block_9091 : block 9091 = true := by decide +kernel
private theorem block_9092 : block 9092 = true := by decide +kernel
private theorem block_9093 : block 9093 = true := by decide +kernel
private theorem block_9094 : block 9094 = true := by decide +kernel
private theorem block_9095 : block 9095 = true := by decide +kernel
private theorem block_9096 : block 9096 = true := by decide +kernel
private theorem block_9097 : block 9097 = true := by decide +kernel
private theorem block_9098 : block 9098 = true := by decide +kernel
private theorem block_9099 : block 9099 = true := by decide +kernel

theorem checked_S649 (b : ℕ) (hl : 9086 ≤ b) (hh : b < 9100) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9086 ∨ b = 9087 ∨ b = 9088 ∨ b = 9089 ∨ b = 9090 ∨ b = 9091 ∨ b = 9092 ∨ b = 9093 ∨ b = 9094 ∨ b = 9095 ∨ b = 9096 ∨ b = 9097 ∨ b = 9098 ∨ b = 9099 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9086
  · exact block_9087
  · exact block_9088
  · exact block_9089
  · exact block_9090
  · exact block_9091
  · exact block_9092
  · exact block_9093
  · exact block_9094
  · exact block_9095
  · exact block_9096
  · exact block_9097
  · exact block_9098
  · exact block_9099

end BFAsymptotic.ExactNode.CachedNode22
