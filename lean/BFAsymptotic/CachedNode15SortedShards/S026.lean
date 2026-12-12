import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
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

theorem checked_S026 (b : ℕ) (hl : 182 ≤ b) (hh : b < 189) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 182 ∨ b = 183 ∨ b = 184 ∨ b = 185 ∨ b = 186 ∨ b = 187 ∨ b = 188 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_182
  · exact block_183
  · exact block_184
  · exact block_185
  · exact block_186
  · exact block_187
  · exact block_188

end BFAsymptotic.ExactNode.CachedNode15Sorted
