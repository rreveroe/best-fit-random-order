import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_973 : block 973 = true := by decide +kernel
private theorem block_974 : block 974 = true := by decide +kernel
private theorem block_975 : block 975 = true := by decide +kernel
private theorem block_976 : block 976 = true := by decide +kernel
private theorem block_977 : block 977 = true := by decide +kernel
private theorem block_978 : block 978 = true := by decide +kernel
private theorem block_979 : block 979 = true := by decide +kernel

theorem checked_S139 (b : ℕ) (hl : 973 ≤ b) (hh : b < 980) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 973 ∨ b = 974 ∨ b = 975 ∨ b = 976 ∨ b = 977 ∨ b = 978 ∨ b = 979 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_973
  · exact block_974
  · exact block_975
  · exact block_976
  · exact block_977
  · exact block_978
  · exact block_979

end BFAsymptotic.ExactNode.CachedNode15Sorted
