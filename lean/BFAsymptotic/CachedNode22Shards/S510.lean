import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7140 : block 7140 = true := by decide +kernel
private theorem block_7141 : block 7141 = true := by decide +kernel
private theorem block_7142 : block 7142 = true := by decide +kernel
private theorem block_7143 : block 7143 = true := by decide +kernel
private theorem block_7144 : block 7144 = true := by decide +kernel
private theorem block_7145 : block 7145 = true := by decide +kernel
private theorem block_7146 : block 7146 = true := by decide +kernel
private theorem block_7147 : block 7147 = true := by decide +kernel
private theorem block_7148 : block 7148 = true := by decide +kernel
private theorem block_7149 : block 7149 = true := by decide +kernel
private theorem block_7150 : block 7150 = true := by decide +kernel
private theorem block_7151 : block 7151 = true := by decide +kernel
private theorem block_7152 : block 7152 = true := by decide +kernel
private theorem block_7153 : block 7153 = true := by decide +kernel

theorem checked_S510 (b : ℕ) (hl : 7140 ≤ b) (hh : b < 7154) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7140 ∨ b = 7141 ∨ b = 7142 ∨ b = 7143 ∨ b = 7144 ∨ b = 7145 ∨ b = 7146 ∨ b = 7147 ∨ b = 7148 ∨ b = 7149 ∨ b = 7150 ∨ b = 7151 ∨ b = 7152 ∨ b = 7153 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7140
  · exact block_7141
  · exact block_7142
  · exact block_7143
  · exact block_7144
  · exact block_7145
  · exact block_7146
  · exact block_7147
  · exact block_7148
  · exact block_7149
  · exact block_7150
  · exact block_7151
  · exact block_7152
  · exact block_7153

end BFAsymptotic.ExactNode.CachedNode22
