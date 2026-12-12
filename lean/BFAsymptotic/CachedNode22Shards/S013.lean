import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_182 : block 182 = true := by decide +kernel
private theorem block_183 : block 183 = true := by decide +kernel
private theorem block_184 : block 184 = true := by decide +kernel
private theorem block_185 : block 185 = true := by decide +kernel
private theorem block_186 : block 186 = true := by decide +kernel
private theorem block_187 : block 187 = true := by decide +kernel
private theorem block_188 : block 188 = true := by decide +kernel
private theorem block_189 : block 189 = true := by decide +kernel
private theorem block_190 : block 190 = true := by decide +kernel
private theorem block_191 : block 191 = true := by decide +kernel
private theorem block_192 : block 192 = true := by decide +kernel
private theorem block_193 : block 193 = true := by decide +kernel
private theorem block_194 : block 194 = true := by decide +kernel
private theorem block_195 : block 195 = true := by decide +kernel

theorem checked_S013 (b : ℕ) (hl : 182 ≤ b) (hh : b < 196) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 182 ∨ b = 183 ∨ b = 184 ∨ b = 185 ∨ b = 186 ∨ b = 187 ∨ b = 188 ∨ b = 189 ∨ b = 190 ∨ b = 191 ∨ b = 192 ∨ b = 193 ∨ b = 194 ∨ b = 195 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_182
  · exact block_183
  · exact block_184
  · exact block_185
  · exact block_186
  · exact block_187
  · exact block_188
  · exact block_189
  · exact block_190
  · exact block_191
  · exact block_192
  · exact block_193
  · exact block_194
  · exact block_195

end BFAsymptotic.ExactNode.CachedNode22
