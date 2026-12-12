import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2184 : block 2184 = true := by decide +kernel
private theorem block_2185 : block 2185 = true := by decide +kernel
private theorem block_2186 : block 2186 = true := by decide +kernel
private theorem block_2187 : block 2187 = true := by decide +kernel
private theorem block_2188 : block 2188 = true := by decide +kernel
private theorem block_2189 : block 2189 = true := by decide +kernel
private theorem block_2190 : block 2190 = true := by decide +kernel

theorem checked_S312 (b : ℕ) (hl : 2184 ≤ b) (hh : b < 2191) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2184 ∨ b = 2185 ∨ b = 2186 ∨ b = 2187 ∨ b = 2188 ∨ b = 2189 ∨ b = 2190 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2184
  · exact block_2185
  · exact block_2186
  · exact block_2187
  · exact block_2188
  · exact block_2189
  · exact block_2190

end BFAsymptotic.ExactNode.CachedNode15Sorted
