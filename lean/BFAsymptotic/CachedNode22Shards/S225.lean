import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3150 : block 3150 = true := by decide +kernel
private theorem block_3151 : block 3151 = true := by decide +kernel
private theorem block_3152 : block 3152 = true := by decide +kernel
private theorem block_3153 : block 3153 = true := by decide +kernel
private theorem block_3154 : block 3154 = true := by decide +kernel
private theorem block_3155 : block 3155 = true := by decide +kernel
private theorem block_3156 : block 3156 = true := by decide +kernel
private theorem block_3157 : block 3157 = true := by decide +kernel
private theorem block_3158 : block 3158 = true := by decide +kernel
private theorem block_3159 : block 3159 = true := by decide +kernel
private theorem block_3160 : block 3160 = true := by decide +kernel
private theorem block_3161 : block 3161 = true := by decide +kernel
private theorem block_3162 : block 3162 = true := by decide +kernel
private theorem block_3163 : block 3163 = true := by decide +kernel

theorem checked_S225 (b : ℕ) (hl : 3150 ≤ b) (hh : b < 3164) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3150 ∨ b = 3151 ∨ b = 3152 ∨ b = 3153 ∨ b = 3154 ∨ b = 3155 ∨ b = 3156 ∨ b = 3157 ∨ b = 3158 ∨ b = 3159 ∨ b = 3160 ∨ b = 3161 ∨ b = 3162 ∨ b = 3163 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3150
  · exact block_3151
  · exact block_3152
  · exact block_3153
  · exact block_3154
  · exact block_3155
  · exact block_3156
  · exact block_3157
  · exact block_3158
  · exact block_3159
  · exact block_3160
  · exact block_3161
  · exact block_3162
  · exact block_3163

end BFAsymptotic.ExactNode.CachedNode22
