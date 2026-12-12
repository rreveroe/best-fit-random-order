import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7042 : block 7042 = true := by decide +kernel
private theorem block_7043 : block 7043 = true := by decide +kernel
private theorem block_7044 : block 7044 = true := by decide +kernel
private theorem block_7045 : block 7045 = true := by decide +kernel
private theorem block_7046 : block 7046 = true := by decide +kernel
private theorem block_7047 : block 7047 = true := by decide +kernel
private theorem block_7048 : block 7048 = true := by decide +kernel
private theorem block_7049 : block 7049 = true := by decide +kernel
private theorem block_7050 : block 7050 = true := by decide +kernel
private theorem block_7051 : block 7051 = true := by decide +kernel
private theorem block_7052 : block 7052 = true := by decide +kernel
private theorem block_7053 : block 7053 = true := by decide +kernel
private theorem block_7054 : block 7054 = true := by decide +kernel
private theorem block_7055 : block 7055 = true := by decide +kernel

theorem checked_S503 (b : ℕ) (hl : 7042 ≤ b) (hh : b < 7056) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7042 ∨ b = 7043 ∨ b = 7044 ∨ b = 7045 ∨ b = 7046 ∨ b = 7047 ∨ b = 7048 ∨ b = 7049 ∨ b = 7050 ∨ b = 7051 ∨ b = 7052 ∨ b = 7053 ∨ b = 7054 ∨ b = 7055 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7042
  · exact block_7043
  · exact block_7044
  · exact block_7045
  · exact block_7046
  · exact block_7047
  · exact block_7048
  · exact block_7049
  · exact block_7050
  · exact block_7051
  · exact block_7052
  · exact block_7053
  · exact block_7054
  · exact block_7055

end BFAsymptotic.ExactNode.CachedNode22
