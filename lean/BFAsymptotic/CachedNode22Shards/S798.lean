import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11172 : block 11172 = true := by decide +kernel
private theorem block_11173 : block 11173 = true := by decide +kernel
private theorem block_11174 : block 11174 = true := by decide +kernel
private theorem block_11175 : block 11175 = true := by decide +kernel
private theorem block_11176 : block 11176 = true := by decide +kernel
private theorem block_11177 : block 11177 = true := by decide +kernel
private theorem block_11178 : block 11178 = true := by decide +kernel
private theorem block_11179 : block 11179 = true := by decide +kernel
private theorem block_11180 : block 11180 = true := by decide +kernel
private theorem block_11181 : block 11181 = true := by decide +kernel
private theorem block_11182 : block 11182 = true := by decide +kernel
private theorem block_11183 : block 11183 = true := by decide +kernel
private theorem block_11184 : block 11184 = true := by decide +kernel
private theorem block_11185 : block 11185 = true := by decide +kernel

theorem checked_S798 (b : ℕ) (hl : 11172 ≤ b) (hh : b < 11186) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11172 ∨ b = 11173 ∨ b = 11174 ∨ b = 11175 ∨ b = 11176 ∨ b = 11177 ∨ b = 11178 ∨ b = 11179 ∨ b = 11180 ∨ b = 11181 ∨ b = 11182 ∨ b = 11183 ∨ b = 11184 ∨ b = 11185 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11172
  · exact block_11173
  · exact block_11174
  · exact block_11175
  · exact block_11176
  · exact block_11177
  · exact block_11178
  · exact block_11179
  · exact block_11180
  · exact block_11181
  · exact block_11182
  · exact block_11183
  · exact block_11184
  · exact block_11185

end BFAsymptotic.ExactNode.CachedNode22
