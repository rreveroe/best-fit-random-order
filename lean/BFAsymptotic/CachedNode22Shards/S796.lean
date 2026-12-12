import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11144 : block 11144 = true := by decide +kernel
private theorem block_11145 : block 11145 = true := by decide +kernel
private theorem block_11146 : block 11146 = true := by decide +kernel
private theorem block_11147 : block 11147 = true := by decide +kernel
private theorem block_11148 : block 11148 = true := by decide +kernel
private theorem block_11149 : block 11149 = true := by decide +kernel
private theorem block_11150 : block 11150 = true := by decide +kernel
private theorem block_11151 : block 11151 = true := by decide +kernel
private theorem block_11152 : block 11152 = true := by decide +kernel
private theorem block_11153 : block 11153 = true := by decide +kernel
private theorem block_11154 : block 11154 = true := by decide +kernel
private theorem block_11155 : block 11155 = true := by decide +kernel
private theorem block_11156 : block 11156 = true := by decide +kernel
private theorem block_11157 : block 11157 = true := by decide +kernel

theorem checked_S796 (b : ℕ) (hl : 11144 ≤ b) (hh : b < 11158) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11144 ∨ b = 11145 ∨ b = 11146 ∨ b = 11147 ∨ b = 11148 ∨ b = 11149 ∨ b = 11150 ∨ b = 11151 ∨ b = 11152 ∨ b = 11153 ∨ b = 11154 ∨ b = 11155 ∨ b = 11156 ∨ b = 11157 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11144
  · exact block_11145
  · exact block_11146
  · exact block_11147
  · exact block_11148
  · exact block_11149
  · exact block_11150
  · exact block_11151
  · exact block_11152
  · exact block_11153
  · exact block_11154
  · exact block_11155
  · exact block_11156
  · exact block_11157

end BFAsymptotic.ExactNode.CachedNode22
