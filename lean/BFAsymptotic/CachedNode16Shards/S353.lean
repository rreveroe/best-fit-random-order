import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3177 : block 3177 = true := by decide +kernel
private theorem block_3178 : block 3178 = true := by decide +kernel
private theorem block_3179 : block 3179 = true := by decide +kernel
private theorem block_3180 : block 3180 = true := by decide +kernel
private theorem block_3181 : block 3181 = true := by decide +kernel
private theorem block_3182 : block 3182 = true := by decide +kernel
private theorem block_3183 : block 3183 = true := by decide +kernel
private theorem block_3184 : block 3184 = true := by decide +kernel
private theorem block_3185 : block 3185 = true := by decide +kernel

theorem checked_S353 (b : ℕ) (hl : 3177 ≤ b) (hh : b < 3186) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3177 ∨ b = 3178 ∨ b = 3179 ∨ b = 3180 ∨ b = 3181 ∨ b = 3182 ∨ b = 3183 ∨ b = 3184 ∨ b = 3185 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3177
  · exact block_3178
  · exact block_3179
  · exact block_3180
  · exact block_3181
  · exact block_3182
  · exact block_3183
  · exact block_3184
  · exact block_3185

end BFAsymptotic.ExactNode.CachedNode16
