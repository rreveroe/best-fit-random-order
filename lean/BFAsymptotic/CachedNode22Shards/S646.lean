import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9044 : block 9044 = true := by decide +kernel
private theorem block_9045 : block 9045 = true := by decide +kernel
private theorem block_9046 : block 9046 = true := by decide +kernel
private theorem block_9047 : block 9047 = true := by decide +kernel
private theorem block_9048 : block 9048 = true := by decide +kernel
private theorem block_9049 : block 9049 = true := by decide +kernel
private theorem block_9050 : block 9050 = true := by decide +kernel
private theorem block_9051 : block 9051 = true := by decide +kernel
private theorem block_9052 : block 9052 = true := by decide +kernel
private theorem block_9053 : block 9053 = true := by decide +kernel
private theorem block_9054 : block 9054 = true := by decide +kernel
private theorem block_9055 : block 9055 = true := by decide +kernel
private theorem block_9056 : block 9056 = true := by decide +kernel
private theorem block_9057 : block 9057 = true := by decide +kernel

theorem checked_S646 (b : ℕ) (hl : 9044 ≤ b) (hh : b < 9058) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9044 ∨ b = 9045 ∨ b = 9046 ∨ b = 9047 ∨ b = 9048 ∨ b = 9049 ∨ b = 9050 ∨ b = 9051 ∨ b = 9052 ∨ b = 9053 ∨ b = 9054 ∨ b = 9055 ∨ b = 9056 ∨ b = 9057 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9044
  · exact block_9045
  · exact block_9046
  · exact block_9047
  · exact block_9048
  · exact block_9049
  · exact block_9050
  · exact block_9051
  · exact block_9052
  · exact block_9053
  · exact block_9054
  · exact block_9055
  · exact block_9056
  · exact block_9057

end BFAsymptotic.ExactNode.CachedNode22
