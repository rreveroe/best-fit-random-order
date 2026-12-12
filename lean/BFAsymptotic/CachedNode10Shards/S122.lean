import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_976 : block 976 = true := by decide +kernel
private theorem block_977 : block 977 = true := by decide +kernel
private theorem block_978 : block 978 = true := by decide +kernel
private theorem block_979 : block 979 = true := by decide +kernel
private theorem block_980 : block 980 = true := by decide +kernel
private theorem block_981 : block 981 = true := by decide +kernel
private theorem block_982 : block 982 = true := by decide +kernel
private theorem block_983 : block 983 = true := by decide +kernel

theorem checked_S122 (b : ℕ) (hl : 976 ≤ b) (hh : b < 984) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 976 ∨ b = 977 ∨ b = 978 ∨ b = 979 ∨ b = 980 ∨ b = 981 ∨ b = 982 ∨ b = 983 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_976
  · exact block_977
  · exact block_978
  · exact block_979
  · exact block_980
  · exact block_981
  · exact block_982
  · exact block_983

end BFAsymptotic.ExactNode.CachedNode10
