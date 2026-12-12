import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2968 : block 2968 = true := by decide +kernel
private theorem block_2969 : block 2969 = true := by decide +kernel
private theorem block_2970 : block 2970 = true := by decide +kernel
private theorem block_2971 : block 2971 = true := by decide +kernel
private theorem block_2972 : block 2972 = true := by decide +kernel
private theorem block_2973 : block 2973 = true := by decide +kernel
private theorem block_2974 : block 2974 = true := by decide +kernel
private theorem block_2975 : block 2975 = true := by decide +kernel
private theorem block_2976 : block 2976 = true := by decide +kernel
private theorem block_2977 : block 2977 = true := by decide +kernel
private theorem block_2978 : block 2978 = true := by decide +kernel
private theorem block_2979 : block 2979 = true := by decide +kernel
private theorem block_2980 : block 2980 = true := by decide +kernel
private theorem block_2981 : block 2981 = true := by decide +kernel

theorem checked_S212 (b : ℕ) (hl : 2968 ≤ b) (hh : b < 2982) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2968 ∨ b = 2969 ∨ b = 2970 ∨ b = 2971 ∨ b = 2972 ∨ b = 2973 ∨ b = 2974 ∨ b = 2975 ∨ b = 2976 ∨ b = 2977 ∨ b = 2978 ∨ b = 2979 ∨ b = 2980 ∨ b = 2981 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2968
  · exact block_2969
  · exact block_2970
  · exact block_2971
  · exact block_2972
  · exact block_2973
  · exact block_2974
  · exact block_2975
  · exact block_2976
  · exact block_2977
  · exact block_2978
  · exact block_2979
  · exact block_2980
  · exact block_2981

end BFAsymptotic.ExactNode.CachedNode22
