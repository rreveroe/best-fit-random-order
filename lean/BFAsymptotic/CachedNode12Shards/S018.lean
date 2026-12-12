import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_180 : block 180 = true := by decide +kernel
private theorem block_181 : block 181 = true := by decide +kernel
private theorem block_182 : block 182 = true := by decide +kernel
private theorem block_183 : block 183 = true := by decide +kernel
private theorem block_184 : block 184 = true := by decide +kernel
private theorem block_185 : block 185 = true := by decide +kernel
private theorem block_186 : block 186 = true := by decide +kernel
private theorem block_187 : block 187 = true := by decide +kernel
private theorem block_188 : block 188 = true := by decide +kernel
private theorem block_189 : block 189 = true := by decide +kernel

theorem checked_S018 (b : ℕ) (hl : 180 ≤ b) (hh : b < 190) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 180 ∨ b = 181 ∨ b = 182 ∨ b = 183 ∨ b = 184 ∨ b = 185 ∨ b = 186 ∨ b = 187 ∨ b = 188 ∨ b = 189 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_180
  · exact block_181
  · exact block_182
  · exact block_183
  · exact block_184
  · exact block_185
  · exact block_186
  · exact block_187
  · exact block_188
  · exact block_189

end BFAsymptotic.ExactNode.CachedNode12
