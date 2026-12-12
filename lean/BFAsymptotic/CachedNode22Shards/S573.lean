import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8022 : block 8022 = true := by decide +kernel
private theorem block_8023 : block 8023 = true := by decide +kernel
private theorem block_8024 : block 8024 = true := by decide +kernel
private theorem block_8025 : block 8025 = true := by decide +kernel
private theorem block_8026 : block 8026 = true := by decide +kernel
private theorem block_8027 : block 8027 = true := by decide +kernel
private theorem block_8028 : block 8028 = true := by decide +kernel
private theorem block_8029 : block 8029 = true := by decide +kernel
private theorem block_8030 : block 8030 = true := by decide +kernel
private theorem block_8031 : block 8031 = true := by decide +kernel
private theorem block_8032 : block 8032 = true := by decide +kernel
private theorem block_8033 : block 8033 = true := by decide +kernel
private theorem block_8034 : block 8034 = true := by decide +kernel
private theorem block_8035 : block 8035 = true := by decide +kernel

theorem checked_S573 (b : ℕ) (hl : 8022 ≤ b) (hh : b < 8036) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8022 ∨ b = 8023 ∨ b = 8024 ∨ b = 8025 ∨ b = 8026 ∨ b = 8027 ∨ b = 8028 ∨ b = 8029 ∨ b = 8030 ∨ b = 8031 ∨ b = 8032 ∨ b = 8033 ∨ b = 8034 ∨ b = 8035 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8022
  · exact block_8023
  · exact block_8024
  · exact block_8025
  · exact block_8026
  · exact block_8027
  · exact block_8028
  · exact block_8029
  · exact block_8030
  · exact block_8031
  · exact block_8032
  · exact block_8033
  · exact block_8034
  · exact block_8035

end BFAsymptotic.ExactNode.CachedNode22
