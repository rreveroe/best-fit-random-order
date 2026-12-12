import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2954 : block 2954 = true := by decide +kernel
private theorem block_2955 : block 2955 = true := by decide +kernel
private theorem block_2956 : block 2956 = true := by decide +kernel
private theorem block_2957 : block 2957 = true := by decide +kernel
private theorem block_2958 : block 2958 = true := by decide +kernel
private theorem block_2959 : block 2959 = true := by decide +kernel
private theorem block_2960 : block 2960 = true := by decide +kernel
private theorem block_2961 : block 2961 = true := by decide +kernel
private theorem block_2962 : block 2962 = true := by decide +kernel
private theorem block_2963 : block 2963 = true := by decide +kernel
private theorem block_2964 : block 2964 = true := by decide +kernel
private theorem block_2965 : block 2965 = true := by decide +kernel
private theorem block_2966 : block 2966 = true := by decide +kernel
private theorem block_2967 : block 2967 = true := by decide +kernel

theorem checked_S211 (b : ℕ) (hl : 2954 ≤ b) (hh : b < 2968) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2954 ∨ b = 2955 ∨ b = 2956 ∨ b = 2957 ∨ b = 2958 ∨ b = 2959 ∨ b = 2960 ∨ b = 2961 ∨ b = 2962 ∨ b = 2963 ∨ b = 2964 ∨ b = 2965 ∨ b = 2966 ∨ b = 2967 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2954
  · exact block_2955
  · exact block_2956
  · exact block_2957
  · exact block_2958
  · exact block_2959
  · exact block_2960
  · exact block_2961
  · exact block_2962
  · exact block_2963
  · exact block_2964
  · exact block_2965
  · exact block_2966
  · exact block_2967

end BFAsymptotic.ExactNode.CachedNode22
