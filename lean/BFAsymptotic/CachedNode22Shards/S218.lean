import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3052 : block 3052 = true := by decide +kernel
private theorem block_3053 : block 3053 = true := by decide +kernel
private theorem block_3054 : block 3054 = true := by decide +kernel
private theorem block_3055 : block 3055 = true := by decide +kernel
private theorem block_3056 : block 3056 = true := by decide +kernel
private theorem block_3057 : block 3057 = true := by decide +kernel
private theorem block_3058 : block 3058 = true := by decide +kernel
private theorem block_3059 : block 3059 = true := by decide +kernel
private theorem block_3060 : block 3060 = true := by decide +kernel
private theorem block_3061 : block 3061 = true := by decide +kernel
private theorem block_3062 : block 3062 = true := by decide +kernel
private theorem block_3063 : block 3063 = true := by decide +kernel
private theorem block_3064 : block 3064 = true := by decide +kernel
private theorem block_3065 : block 3065 = true := by decide +kernel

theorem checked_S218 (b : ℕ) (hl : 3052 ≤ b) (hh : b < 3066) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3052 ∨ b = 3053 ∨ b = 3054 ∨ b = 3055 ∨ b = 3056 ∨ b = 3057 ∨ b = 3058 ∨ b = 3059 ∨ b = 3060 ∨ b = 3061 ∨ b = 3062 ∨ b = 3063 ∨ b = 3064 ∨ b = 3065 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3052
  · exact block_3053
  · exact block_3054
  · exact block_3055
  · exact block_3056
  · exact block_3057
  · exact block_3058
  · exact block_3059
  · exact block_3060
  · exact block_3061
  · exact block_3062
  · exact block_3063
  · exact block_3064
  · exact block_3065

end BFAsymptotic.ExactNode.CachedNode22
