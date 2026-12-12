import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5152 : block 5152 = true := by decide +kernel
private theorem block_5153 : block 5153 = true := by decide +kernel
private theorem block_5154 : block 5154 = true := by decide +kernel
private theorem block_5155 : block 5155 = true := by decide +kernel
private theorem block_5156 : block 5156 = true := by decide +kernel
private theorem block_5157 : block 5157 = true := by decide +kernel
private theorem block_5158 : block 5158 = true := by decide +kernel
private theorem block_5159 : block 5159 = true := by decide +kernel
private theorem block_5160 : block 5160 = true := by decide +kernel
private theorem block_5161 : block 5161 = true := by decide +kernel
private theorem block_5162 : block 5162 = true := by decide +kernel
private theorem block_5163 : block 5163 = true := by decide +kernel
private theorem block_5164 : block 5164 = true := by decide +kernel
private theorem block_5165 : block 5165 = true := by decide +kernel

theorem checked_S368 (b : ℕ) (hl : 5152 ≤ b) (hh : b < 5166) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5152 ∨ b = 5153 ∨ b = 5154 ∨ b = 5155 ∨ b = 5156 ∨ b = 5157 ∨ b = 5158 ∨ b = 5159 ∨ b = 5160 ∨ b = 5161 ∨ b = 5162 ∨ b = 5163 ∨ b = 5164 ∨ b = 5165 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5152
  · exact block_5153
  · exact block_5154
  · exact block_5155
  · exact block_5156
  · exact block_5157
  · exact block_5158
  · exact block_5159
  · exact block_5160
  · exact block_5161
  · exact block_5162
  · exact block_5163
  · exact block_5164
  · exact block_5165

end BFAsymptotic.ExactNode.CachedNode22
