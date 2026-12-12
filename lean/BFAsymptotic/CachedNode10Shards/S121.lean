import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_968 : block 968 = true := by decide +kernel
private theorem block_969 : block 969 = true := by decide +kernel
private theorem block_970 : block 970 = true := by decide +kernel
private theorem block_971 : block 971 = true := by decide +kernel
private theorem block_972 : block 972 = true := by decide +kernel
private theorem block_973 : block 973 = true := by decide +kernel
private theorem block_974 : block 974 = true := by decide +kernel
private theorem block_975 : block 975 = true := by decide +kernel

theorem checked_S121 (b : ℕ) (hl : 968 ≤ b) (hh : b < 976) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 968 ∨ b = 969 ∨ b = 970 ∨ b = 971 ∨ b = 972 ∨ b = 973 ∨ b = 974 ∨ b = 975 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_968
  · exact block_969
  · exact block_970
  · exact block_971
  · exact block_972
  · exact block_973
  · exact block_974
  · exact block_975

end BFAsymptotic.ExactNode.CachedNode10
