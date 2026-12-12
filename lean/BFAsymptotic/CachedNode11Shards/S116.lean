import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1160 : block 1160 = true := by decide +kernel
private theorem block_1161 : block 1161 = true := by decide +kernel
private theorem block_1162 : block 1162 = true := by decide +kernel
private theorem block_1163 : block 1163 = true := by decide +kernel
private theorem block_1164 : block 1164 = true := by decide +kernel
private theorem block_1165 : block 1165 = true := by decide +kernel
private theorem block_1166 : block 1166 = true := by decide +kernel
private theorem block_1167 : block 1167 = true := by decide +kernel
private theorem block_1168 : block 1168 = true := by decide +kernel
private theorem block_1169 : block 1169 = true := by decide +kernel

theorem checked_S116 (b : ℕ) (hl : 1160 ≤ b) (hh : b < 1170) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 1160 ∨ b = 1161 ∨ b = 1162 ∨ b = 1163 ∨ b = 1164 ∨ b = 1165 ∨ b = 1166 ∨ b = 1167 ∨ b = 1168 ∨ b = 1169 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1160
  · exact block_1161
  · exact block_1162
  · exact block_1163
  · exact block_1164
  · exact block_1165
  · exact block_1166
  · exact block_1167
  · exact block_1168
  · exact block_1169

end BFAsymptotic.ExactNode.CachedNode11
