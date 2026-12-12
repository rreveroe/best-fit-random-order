import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1022 : block 1022 = true := by decide +kernel
private theorem block_1023 : block 1023 = true := by decide +kernel
private theorem block_1024 : block 1024 = true := by decide +kernel
private theorem block_1025 : block 1025 = true := by decide +kernel
private theorem block_1026 : block 1026 = true := by decide +kernel
private theorem block_1027 : block 1027 = true := by decide +kernel
private theorem block_1028 : block 1028 = true := by decide +kernel
private theorem block_1029 : block 1029 = true := by decide +kernel
private theorem block_1030 : block 1030 = true := by decide +kernel
private theorem block_1031 : block 1031 = true := by decide +kernel
private theorem block_1032 : block 1032 = true := by decide +kernel
private theorem block_1033 : block 1033 = true := by decide +kernel
private theorem block_1034 : block 1034 = true := by decide +kernel
private theorem block_1035 : block 1035 = true := by decide +kernel

theorem checked_S073 (b : ℕ) (hl : 1022 ≤ b) (hh : b < 1036) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1022 ∨ b = 1023 ∨ b = 1024 ∨ b = 1025 ∨ b = 1026 ∨ b = 1027 ∨ b = 1028 ∨ b = 1029 ∨ b = 1030 ∨ b = 1031 ∨ b = 1032 ∨ b = 1033 ∨ b = 1034 ∨ b = 1035 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1022
  · exact block_1023
  · exact block_1024
  · exact block_1025
  · exact block_1026
  · exact block_1027
  · exact block_1028
  · exact block_1029
  · exact block_1030
  · exact block_1031
  · exact block_1032
  · exact block_1033
  · exact block_1034
  · exact block_1035

end BFAsymptotic.ExactNode.CachedNode22
