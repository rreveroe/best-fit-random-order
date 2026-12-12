import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_966 : block 966 = true := by decide +kernel
private theorem block_967 : block 967 = true := by decide +kernel
private theorem block_968 : block 968 = true := by decide +kernel
private theorem block_969 : block 969 = true := by decide +kernel
private theorem block_970 : block 970 = true := by decide +kernel
private theorem block_971 : block 971 = true := by decide +kernel
private theorem block_972 : block 972 = true := by decide +kernel

theorem checked_S138 (b : ℕ) (hl : 966 ≤ b) (hh : b < 973) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 966 ∨ b = 967 ∨ b = 968 ∨ b = 969 ∨ b = 970 ∨ b = 971 ∨ b = 972 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_966
  · exact block_967
  · exact block_968
  · exact block_969
  · exact block_970
  · exact block_971
  · exact block_972

end BFAsymptotic.ExactNode.CachedNode15Sorted
