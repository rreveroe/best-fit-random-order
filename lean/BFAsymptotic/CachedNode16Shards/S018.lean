import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_162 : block 162 = true := by decide +kernel
private theorem block_163 : block 163 = true := by decide +kernel
private theorem block_164 : block 164 = true := by decide +kernel
private theorem block_165 : block 165 = true := by decide +kernel
private theorem block_166 : block 166 = true := by decide +kernel
private theorem block_167 : block 167 = true := by decide +kernel
private theorem block_168 : block 168 = true := by decide +kernel
private theorem block_169 : block 169 = true := by decide +kernel
private theorem block_170 : block 170 = true := by decide +kernel

theorem checked_S018 (b : ℕ) (hl : 162 ≤ b) (hh : b < 171) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 162 ∨ b = 163 ∨ b = 164 ∨ b = 165 ∨ b = 166 ∨ b = 167 ∨ b = 168 ∨ b = 169 ∨ b = 170 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_162
  · exact block_163
  · exact block_164
  · exact block_165
  · exact block_166
  · exact block_167
  · exact block_168
  · exact block_169
  · exact block_170

end BFAsymptotic.ExactNode.CachedNode16
