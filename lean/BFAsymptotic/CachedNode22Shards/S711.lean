import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9954 : block 9954 = true := by decide +kernel
private theorem block_9955 : block 9955 = true := by decide +kernel
private theorem block_9956 : block 9956 = true := by decide +kernel
private theorem block_9957 : block 9957 = true := by decide +kernel
private theorem block_9958 : block 9958 = true := by decide +kernel
private theorem block_9959 : block 9959 = true := by decide +kernel
private theorem block_9960 : block 9960 = true := by decide +kernel
private theorem block_9961 : block 9961 = true := by decide +kernel
private theorem block_9962 : block 9962 = true := by decide +kernel
private theorem block_9963 : block 9963 = true := by decide +kernel
private theorem block_9964 : block 9964 = true := by decide +kernel
private theorem block_9965 : block 9965 = true := by decide +kernel
private theorem block_9966 : block 9966 = true := by decide +kernel
private theorem block_9967 : block 9967 = true := by decide +kernel

theorem checked_S711 (b : ℕ) (hl : 9954 ≤ b) (hh : b < 9968) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9954 ∨ b = 9955 ∨ b = 9956 ∨ b = 9957 ∨ b = 9958 ∨ b = 9959 ∨ b = 9960 ∨ b = 9961 ∨ b = 9962 ∨ b = 9963 ∨ b = 9964 ∨ b = 9965 ∨ b = 9966 ∨ b = 9967 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9954
  · exact block_9955
  · exact block_9956
  · exact block_9957
  · exact block_9958
  · exact block_9959
  · exact block_9960
  · exact block_9961
  · exact block_9962
  · exact block_9963
  · exact block_9964
  · exact block_9965
  · exact block_9966
  · exact block_9967

end BFAsymptotic.ExactNode.CachedNode22
