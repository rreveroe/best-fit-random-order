import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1030 : block 1030 = true := by decide +kernel
private theorem block_1031 : block 1031 = true := by decide +kernel
private theorem block_1032 : block 1032 = true := by decide +kernel
private theorem block_1033 : block 1033 = true := by decide +kernel
private theorem block_1034 : block 1034 = true := by decide +kernel
private theorem block_1035 : block 1035 = true := by decide +kernel
private theorem block_1036 : block 1036 = true := by decide +kernel
private theorem block_1037 : block 1037 = true := by decide +kernel
private theorem block_1038 : block 1038 = true := by decide +kernel
private theorem block_1039 : block 1039 = true := by decide +kernel

theorem checked_S103 (b : ℕ) (hl : 1030 ≤ b) (hh : b < 1040) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 1030 ∨ b = 1031 ∨ b = 1032 ∨ b = 1033 ∨ b = 1034 ∨ b = 1035 ∨ b = 1036 ∨ b = 1037 ∨ b = 1038 ∨ b = 1039 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1030
  · exact block_1031
  · exact block_1032
  · exact block_1033
  · exact block_1034
  · exact block_1035
  · exact block_1036
  · exact block_1037
  · exact block_1038
  · exact block_1039

end BFAsymptotic.ExactNode.CachedNode11
