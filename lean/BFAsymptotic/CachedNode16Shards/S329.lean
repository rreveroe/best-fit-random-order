import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2961 : block 2961 = true := by decide +kernel
private theorem block_2962 : block 2962 = true := by decide +kernel
private theorem block_2963 : block 2963 = true := by decide +kernel
private theorem block_2964 : block 2964 = true := by decide +kernel
private theorem block_2965 : block 2965 = true := by decide +kernel
private theorem block_2966 : block 2966 = true := by decide +kernel
private theorem block_2967 : block 2967 = true := by decide +kernel
private theorem block_2968 : block 2968 = true := by decide +kernel
private theorem block_2969 : block 2969 = true := by decide +kernel

theorem checked_S329 (b : ℕ) (hl : 2961 ≤ b) (hh : b < 2970) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2961 ∨ b = 2962 ∨ b = 2963 ∨ b = 2964 ∨ b = 2965 ∨ b = 2966 ∨ b = 2967 ∨ b = 2968 ∨ b = 2969 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2961
  · exact block_2962
  · exact block_2963
  · exact block_2964
  · exact block_2965
  · exact block_2966
  · exact block_2967
  · exact block_2968
  · exact block_2969

end BFAsymptotic.ExactNode.CachedNode16
