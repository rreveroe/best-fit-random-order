import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1050 : block 1050 = true := by decide +kernel
private theorem block_1051 : block 1051 = true := by decide +kernel
private theorem block_1052 : block 1052 = true := by decide +kernel
private theorem block_1053 : block 1053 = true := by decide +kernel
private theorem block_1054 : block 1054 = true := by decide +kernel
private theorem block_1055 : block 1055 = true := by decide +kernel
private theorem block_1056 : block 1056 = true := by decide +kernel
private theorem block_1057 : block 1057 = true := by decide +kernel
private theorem block_1058 : block 1058 = true := by decide +kernel
private theorem block_1059 : block 1059 = true := by decide +kernel
private theorem block_1060 : block 1060 = true := by decide +kernel
private theorem block_1061 : block 1061 = true := by decide +kernel
private theorem block_1062 : block 1062 = true := by decide +kernel
private theorem block_1063 : block 1063 = true := by decide +kernel

theorem checked_S075 (b : ℕ) (hl : 1050 ≤ b) (hh : b < 1064) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1050 ∨ b = 1051 ∨ b = 1052 ∨ b = 1053 ∨ b = 1054 ∨ b = 1055 ∨ b = 1056 ∨ b = 1057 ∨ b = 1058 ∨ b = 1059 ∨ b = 1060 ∨ b = 1061 ∨ b = 1062 ∨ b = 1063 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1050
  · exact block_1051
  · exact block_1052
  · exact block_1053
  · exact block_1054
  · exact block_1055
  · exact block_1056
  · exact block_1057
  · exact block_1058
  · exact block_1059
  · exact block_1060
  · exact block_1061
  · exact block_1062
  · exact block_1063

end BFAsymptotic.ExactNode.CachedNode22
