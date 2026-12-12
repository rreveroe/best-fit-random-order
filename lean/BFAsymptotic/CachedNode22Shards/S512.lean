import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7168 : block 7168 = true := by decide +kernel
private theorem block_7169 : block 7169 = true := by decide +kernel
private theorem block_7170 : block 7170 = true := by decide +kernel
private theorem block_7171 : block 7171 = true := by decide +kernel
private theorem block_7172 : block 7172 = true := by decide +kernel
private theorem block_7173 : block 7173 = true := by decide +kernel
private theorem block_7174 : block 7174 = true := by decide +kernel
private theorem block_7175 : block 7175 = true := by decide +kernel
private theorem block_7176 : block 7176 = true := by decide +kernel
private theorem block_7177 : block 7177 = true := by decide +kernel
private theorem block_7178 : block 7178 = true := by decide +kernel
private theorem block_7179 : block 7179 = true := by decide +kernel
private theorem block_7180 : block 7180 = true := by decide +kernel
private theorem block_7181 : block 7181 = true := by decide +kernel

theorem checked_S512 (b : ℕ) (hl : 7168 ≤ b) (hh : b < 7182) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7168 ∨ b = 7169 ∨ b = 7170 ∨ b = 7171 ∨ b = 7172 ∨ b = 7173 ∨ b = 7174 ∨ b = 7175 ∨ b = 7176 ∨ b = 7177 ∨ b = 7178 ∨ b = 7179 ∨ b = 7180 ∨ b = 7181 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7168
  · exact block_7169
  · exact block_7170
  · exact block_7171
  · exact block_7172
  · exact block_7173
  · exact block_7174
  · exact block_7175
  · exact block_7176
  · exact block_7177
  · exact block_7178
  · exact block_7179
  · exact block_7180
  · exact block_7181

end BFAsymptotic.ExactNode.CachedNode22
