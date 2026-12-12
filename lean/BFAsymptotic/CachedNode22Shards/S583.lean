import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8162 : block 8162 = true := by decide +kernel
private theorem block_8163 : block 8163 = true := by decide +kernel
private theorem block_8164 : block 8164 = true := by decide +kernel
private theorem block_8165 : block 8165 = true := by decide +kernel
private theorem block_8166 : block 8166 = true := by decide +kernel
private theorem block_8167 : block 8167 = true := by decide +kernel
private theorem block_8168 : block 8168 = true := by decide +kernel
private theorem block_8169 : block 8169 = true := by decide +kernel
private theorem block_8170 : block 8170 = true := by decide +kernel
private theorem block_8171 : block 8171 = true := by decide +kernel
private theorem block_8172 : block 8172 = true := by decide +kernel
private theorem block_8173 : block 8173 = true := by decide +kernel
private theorem block_8174 : block 8174 = true := by decide +kernel
private theorem block_8175 : block 8175 = true := by decide +kernel

theorem checked_S583 (b : ℕ) (hl : 8162 ≤ b) (hh : b < 8176) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8162 ∨ b = 8163 ∨ b = 8164 ∨ b = 8165 ∨ b = 8166 ∨ b = 8167 ∨ b = 8168 ∨ b = 8169 ∨ b = 8170 ∨ b = 8171 ∨ b = 8172 ∨ b = 8173 ∨ b = 8174 ∨ b = 8175 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8162
  · exact block_8163
  · exact block_8164
  · exact block_8165
  · exact block_8166
  · exact block_8167
  · exact block_8168
  · exact block_8169
  · exact block_8170
  · exact block_8171
  · exact block_8172
  · exact block_8173
  · exact block_8174
  · exact block_8175

end BFAsymptotic.ExactNode.CachedNode22
