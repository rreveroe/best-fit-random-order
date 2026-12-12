import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_984 : block 984 = true := by decide +kernel
private theorem block_985 : block 985 = true := by decide +kernel
private theorem block_986 : block 986 = true := by decide +kernel
private theorem block_987 : block 987 = true := by decide +kernel
private theorem block_988 : block 988 = true := by decide +kernel
private theorem block_989 : block 989 = true := by decide +kernel
private theorem block_990 : block 990 = true := by decide +kernel
private theorem block_991 : block 991 = true := by decide +kernel

theorem checked_S123 (b : ℕ) (hl : 984 ≤ b) (hh : b < 992) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 984 ∨ b = 985 ∨ b = 986 ∨ b = 987 ∨ b = 988 ∨ b = 989 ∨ b = 990 ∨ b = 991 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_984
  · exact block_985
  · exact block_986
  · exact block_987
  · exact block_988
  · exact block_989
  · exact block_990
  · exact block_991

end BFAsymptotic.ExactNode.CachedNode10
