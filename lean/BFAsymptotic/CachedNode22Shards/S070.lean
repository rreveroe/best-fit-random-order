import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_980 : block 980 = true := by decide +kernel
private theorem block_981 : block 981 = true := by decide +kernel
private theorem block_982 : block 982 = true := by decide +kernel
private theorem block_983 : block 983 = true := by decide +kernel
private theorem block_984 : block 984 = true := by decide +kernel
private theorem block_985 : block 985 = true := by decide +kernel
private theorem block_986 : block 986 = true := by decide +kernel
private theorem block_987 : block 987 = true := by decide +kernel
private theorem block_988 : block 988 = true := by decide +kernel
private theorem block_989 : block 989 = true := by decide +kernel
private theorem block_990 : block 990 = true := by decide +kernel
private theorem block_991 : block 991 = true := by decide +kernel
private theorem block_992 : block 992 = true := by decide +kernel
private theorem block_993 : block 993 = true := by decide +kernel

theorem checked_S070 (b : ℕ) (hl : 980 ≤ b) (hh : b < 994) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 980 ∨ b = 981 ∨ b = 982 ∨ b = 983 ∨ b = 984 ∨ b = 985 ∨ b = 986 ∨ b = 987 ∨ b = 988 ∨ b = 989 ∨ b = 990 ∨ b = 991 ∨ b = 992 ∨ b = 993 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_980
  · exact block_981
  · exact block_982
  · exact block_983
  · exact block_984
  · exact block_985
  · exact block_986
  · exact block_987
  · exact block_988
  · exact block_989
  · exact block_990
  · exact block_991
  · exact block_992
  · exact block_993

end BFAsymptotic.ExactNode.CachedNode22
