import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3159 : block 3159 = true := by decide +kernel
private theorem block_3160 : block 3160 = true := by decide +kernel
private theorem block_3161 : block 3161 = true := by decide +kernel
private theorem block_3162 : block 3162 = true := by decide +kernel
private theorem block_3163 : block 3163 = true := by decide +kernel
private theorem block_3164 : block 3164 = true := by decide +kernel
private theorem block_3165 : block 3165 = true := by decide +kernel
private theorem block_3166 : block 3166 = true := by decide +kernel
private theorem block_3167 : block 3167 = true := by decide +kernel

theorem checked_S351 (b : ℕ) (hl : 3159 ≤ b) (hh : b < 3168) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3159 ∨ b = 3160 ∨ b = 3161 ∨ b = 3162 ∨ b = 3163 ∨ b = 3164 ∨ b = 3165 ∨ b = 3166 ∨ b = 3167 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3159
  · exact block_3160
  · exact block_3161
  · exact block_3162
  · exact block_3163
  · exact block_3164
  · exact block_3165
  · exact block_3166
  · exact block_3167

end BFAsymptotic.ExactNode.CachedNode16
