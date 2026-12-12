import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7154 : block 7154 = true := by decide +kernel
private theorem block_7155 : block 7155 = true := by decide +kernel
private theorem block_7156 : block 7156 = true := by decide +kernel
private theorem block_7157 : block 7157 = true := by decide +kernel
private theorem block_7158 : block 7158 = true := by decide +kernel
private theorem block_7159 : block 7159 = true := by decide +kernel
private theorem block_7160 : block 7160 = true := by decide +kernel
private theorem block_7161 : block 7161 = true := by decide +kernel
private theorem block_7162 : block 7162 = true := by decide +kernel
private theorem block_7163 : block 7163 = true := by decide +kernel
private theorem block_7164 : block 7164 = true := by decide +kernel
private theorem block_7165 : block 7165 = true := by decide +kernel
private theorem block_7166 : block 7166 = true := by decide +kernel
private theorem block_7167 : block 7167 = true := by decide +kernel

theorem checked_S511 (b : ℕ) (hl : 7154 ≤ b) (hh : b < 7168) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7154 ∨ b = 7155 ∨ b = 7156 ∨ b = 7157 ∨ b = 7158 ∨ b = 7159 ∨ b = 7160 ∨ b = 7161 ∨ b = 7162 ∨ b = 7163 ∨ b = 7164 ∨ b = 7165 ∨ b = 7166 ∨ b = 7167 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7154
  · exact block_7155
  · exact block_7156
  · exact block_7157
  · exact block_7158
  · exact block_7159
  · exact block_7160
  · exact block_7161
  · exact block_7162
  · exact block_7163
  · exact block_7164
  · exact block_7165
  · exact block_7166
  · exact block_7167

end BFAsymptotic.ExactNode.CachedNode22
