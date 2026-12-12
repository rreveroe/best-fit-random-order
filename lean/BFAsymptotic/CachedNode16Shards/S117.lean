import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1053 : block 1053 = true := by decide +kernel
private theorem block_1054 : block 1054 = true := by decide +kernel
private theorem block_1055 : block 1055 = true := by decide +kernel
private theorem block_1056 : block 1056 = true := by decide +kernel
private theorem block_1057 : block 1057 = true := by decide +kernel
private theorem block_1058 : block 1058 = true := by decide +kernel
private theorem block_1059 : block 1059 = true := by decide +kernel
private theorem block_1060 : block 1060 = true := by decide +kernel
private theorem block_1061 : block 1061 = true := by decide +kernel

theorem checked_S117 (b : ℕ) (hl : 1053 ≤ b) (hh : b < 1062) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1053 ∨ b = 1054 ∨ b = 1055 ∨ b = 1056 ∨ b = 1057 ∨ b = 1058 ∨ b = 1059 ∨ b = 1060 ∨ b = 1061 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1053
  · exact block_1054
  · exact block_1055
  · exact block_1056
  · exact block_1057
  · exact block_1058
  · exact block_1059
  · exact block_1060
  · exact block_1061

end BFAsymptotic.ExactNode.CachedNode16
