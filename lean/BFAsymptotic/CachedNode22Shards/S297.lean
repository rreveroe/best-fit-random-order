import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4158 : block 4158 = true := by decide +kernel
private theorem block_4159 : block 4159 = true := by decide +kernel
private theorem block_4160 : block 4160 = true := by decide +kernel
private theorem block_4161 : block 4161 = true := by decide +kernel
private theorem block_4162 : block 4162 = true := by decide +kernel
private theorem block_4163 : block 4163 = true := by decide +kernel
private theorem block_4164 : block 4164 = true := by decide +kernel
private theorem block_4165 : block 4165 = true := by decide +kernel
private theorem block_4166 : block 4166 = true := by decide +kernel
private theorem block_4167 : block 4167 = true := by decide +kernel
private theorem block_4168 : block 4168 = true := by decide +kernel
private theorem block_4169 : block 4169 = true := by decide +kernel
private theorem block_4170 : block 4170 = true := by decide +kernel
private theorem block_4171 : block 4171 = true := by decide +kernel

theorem checked_S297 (b : ℕ) (hl : 4158 ≤ b) (hh : b < 4172) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4158 ∨ b = 4159 ∨ b = 4160 ∨ b = 4161 ∨ b = 4162 ∨ b = 4163 ∨ b = 4164 ∨ b = 4165 ∨ b = 4166 ∨ b = 4167 ∨ b = 4168 ∨ b = 4169 ∨ b = 4170 ∨ b = 4171 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4158
  · exact block_4159
  · exact block_4160
  · exact block_4161
  · exact block_4162
  · exact block_4163
  · exact block_4164
  · exact block_4165
  · exact block_4166
  · exact block_4167
  · exact block_4168
  · exact block_4169
  · exact block_4170
  · exact block_4171

end BFAsymptotic.ExactNode.CachedNode22
