import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_189 : block 189 = true := by decide +kernel
private theorem block_190 : block 190 = true := by decide +kernel
private theorem block_191 : block 191 = true := by decide +kernel
private theorem block_192 : block 192 = true := by decide +kernel
private theorem block_193 : block 193 = true := by decide +kernel
private theorem block_194 : block 194 = true := by decide +kernel
private theorem block_195 : block 195 = true := by decide +kernel

theorem checked_S027 (b : ℕ) (hl : 189 ≤ b) (hh : b < 196) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 189 ∨ b = 190 ∨ b = 191 ∨ b = 192 ∨ b = 193 ∨ b = 194 ∨ b = 195 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_189
  · exact block_190
  · exact block_191
  · exact block_192
  · exact block_193
  · exact block_194
  · exact block_195

end BFAsymptotic.ExactNode.CachedNode15Sorted
