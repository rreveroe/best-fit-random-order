import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2149 : block 2149 = true := by decide +kernel
private theorem block_2150 : block 2150 = true := by decide +kernel
private theorem block_2151 : block 2151 = true := by decide +kernel
private theorem block_2152 : block 2152 = true := by decide +kernel
private theorem block_2153 : block 2153 = true := by decide +kernel
private theorem block_2154 : block 2154 = true := by decide +kernel
private theorem block_2155 : block 2155 = true := by decide +kernel

theorem checked_S307 (b : ℕ) (hl : 2149 ≤ b) (hh : b < 2156) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2149 ∨ b = 2150 ∨ b = 2151 ∨ b = 2152 ∨ b = 2153 ∨ b = 2154 ∨ b = 2155 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2149
  · exact block_2150
  · exact block_2151
  · exact block_2152
  · exact block_2153
  · exact block_2154
  · exact block_2155

end BFAsymptotic.ExactNode.CachedNode15Sorted
