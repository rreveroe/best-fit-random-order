import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_972 : block 972 = true := by decide +kernel
private theorem block_973 : block 973 = true := by decide +kernel
private theorem block_974 : block 974 = true := by decide +kernel
private theorem block_975 : block 975 = true := by decide +kernel
private theorem block_976 : block 976 = true := by decide +kernel
private theorem block_977 : block 977 = true := by decide +kernel
private theorem block_978 : block 978 = true := by decide +kernel
private theorem block_979 : block 979 = true := by decide +kernel
private theorem block_980 : block 980 = true := by decide +kernel

theorem checked_S108 (b : ℕ) (hl : 972 ≤ b) (hh : b < 981) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 972 ∨ b = 973 ∨ b = 974 ∨ b = 975 ∨ b = 976 ∨ b = 977 ∨ b = 978 ∨ b = 979 ∨ b = 980 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_972
  · exact block_973
  · exact block_974
  · exact block_975
  · exact block_976
  · exact block_977
  · exact block_978
  · exact block_979
  · exact block_980

end BFAsymptotic.ExactNode.CachedNode16
