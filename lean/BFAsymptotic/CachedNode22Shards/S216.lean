import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3024 : block 3024 = true := by decide +kernel
private theorem block_3025 : block 3025 = true := by decide +kernel
private theorem block_3026 : block 3026 = true := by decide +kernel
private theorem block_3027 : block 3027 = true := by decide +kernel
private theorem block_3028 : block 3028 = true := by decide +kernel
private theorem block_3029 : block 3029 = true := by decide +kernel
private theorem block_3030 : block 3030 = true := by decide +kernel
private theorem block_3031 : block 3031 = true := by decide +kernel
private theorem block_3032 : block 3032 = true := by decide +kernel
private theorem block_3033 : block 3033 = true := by decide +kernel
private theorem block_3034 : block 3034 = true := by decide +kernel
private theorem block_3035 : block 3035 = true := by decide +kernel
private theorem block_3036 : block 3036 = true := by decide +kernel
private theorem block_3037 : block 3037 = true := by decide +kernel

theorem checked_S216 (b : ℕ) (hl : 3024 ≤ b) (hh : b < 3038) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3024 ∨ b = 3025 ∨ b = 3026 ∨ b = 3027 ∨ b = 3028 ∨ b = 3029 ∨ b = 3030 ∨ b = 3031 ∨ b = 3032 ∨ b = 3033 ∨ b = 3034 ∨ b = 3035 ∨ b = 3036 ∨ b = 3037 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3024
  · exact block_3025
  · exact block_3026
  · exact block_3027
  · exact block_3028
  · exact block_3029
  · exact block_3030
  · exact block_3031
  · exact block_3032
  · exact block_3033
  · exact block_3034
  · exact block_3035
  · exact block_3036
  · exact block_3037

end BFAsymptotic.ExactNode.CachedNode22
