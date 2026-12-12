import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2940 : block 2940 = true := by decide +kernel
private theorem block_2941 : block 2941 = true := by decide +kernel
private theorem block_2942 : block 2942 = true := by decide +kernel
private theorem block_2943 : block 2943 = true := by decide +kernel
private theorem block_2944 : block 2944 = true := by decide +kernel
private theorem block_2945 : block 2945 = true := by decide +kernel
private theorem block_2946 : block 2946 = true := by decide +kernel
private theorem block_2947 : block 2947 = true := by decide +kernel
private theorem block_2948 : block 2948 = true := by decide +kernel
private theorem block_2949 : block 2949 = true := by decide +kernel
private theorem block_2950 : block 2950 = true := by decide +kernel
private theorem block_2951 : block 2951 = true := by decide +kernel
private theorem block_2952 : block 2952 = true := by decide +kernel
private theorem block_2953 : block 2953 = true := by decide +kernel

theorem checked_S210 (b : ℕ) (hl : 2940 ≤ b) (hh : b < 2954) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2940 ∨ b = 2941 ∨ b = 2942 ∨ b = 2943 ∨ b = 2944 ∨ b = 2945 ∨ b = 2946 ∨ b = 2947 ∨ b = 2948 ∨ b = 2949 ∨ b = 2950 ∨ b = 2951 ∨ b = 2952 ∨ b = 2953 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2940
  · exact block_2941
  · exact block_2942
  · exact block_2943
  · exact block_2944
  · exact block_2945
  · exact block_2946
  · exact block_2947
  · exact block_2948
  · exact block_2949
  · exact block_2950
  · exact block_2951
  · exact block_2952
  · exact block_2953

end BFAsymptotic.ExactNode.CachedNode22
