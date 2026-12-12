import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5180 : block 5180 = true := by decide +kernel
private theorem block_5181 : block 5181 = true := by decide +kernel
private theorem block_5182 : block 5182 = true := by decide +kernel
private theorem block_5183 : block 5183 = true := by decide +kernel
private theorem block_5184 : block 5184 = true := by decide +kernel
private theorem block_5185 : block 5185 = true := by decide +kernel
private theorem block_5186 : block 5186 = true := by decide +kernel
private theorem block_5187 : block 5187 = true := by decide +kernel
private theorem block_5188 : block 5188 = true := by decide +kernel
private theorem block_5189 : block 5189 = true := by decide +kernel
private theorem block_5190 : block 5190 = true := by decide +kernel
private theorem block_5191 : block 5191 = true := by decide +kernel
private theorem block_5192 : block 5192 = true := by decide +kernel
private theorem block_5193 : block 5193 = true := by decide +kernel

theorem checked_S370 (b : ℕ) (hl : 5180 ≤ b) (hh : b < 5194) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5180 ∨ b = 5181 ∨ b = 5182 ∨ b = 5183 ∨ b = 5184 ∨ b = 5185 ∨ b = 5186 ∨ b = 5187 ∨ b = 5188 ∨ b = 5189 ∨ b = 5190 ∨ b = 5191 ∨ b = 5192 ∨ b = 5193 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5180
  · exact block_5181
  · exact block_5182
  · exact block_5183
  · exact block_5184
  · exact block_5185
  · exact block_5186
  · exact block_5187
  · exact block_5188
  · exact block_5189
  · exact block_5190
  · exact block_5191
  · exact block_5192
  · exact block_5193

end BFAsymptotic.ExactNode.CachedNode22
