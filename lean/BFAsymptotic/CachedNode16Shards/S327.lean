import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2943 : block 2943 = true := by decide +kernel
private theorem block_2944 : block 2944 = true := by decide +kernel
private theorem block_2945 : block 2945 = true := by decide +kernel
private theorem block_2946 : block 2946 = true := by decide +kernel
private theorem block_2947 : block 2947 = true := by decide +kernel
private theorem block_2948 : block 2948 = true := by decide +kernel
private theorem block_2949 : block 2949 = true := by decide +kernel
private theorem block_2950 : block 2950 = true := by decide +kernel
private theorem block_2951 : block 2951 = true := by decide +kernel

theorem checked_S327 (b : ℕ) (hl : 2943 ≤ b) (hh : b < 2952) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2943 ∨ b = 2944 ∨ b = 2945 ∨ b = 2946 ∨ b = 2947 ∨ b = 2948 ∨ b = 2949 ∨ b = 2950 ∨ b = 2951 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2943
  · exact block_2944
  · exact block_2945
  · exact block_2946
  · exact block_2947
  · exact block_2948
  · exact block_2949
  · exact block_2950
  · exact block_2951

end BFAsymptotic.ExactNode.CachedNode16
