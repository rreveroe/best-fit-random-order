import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10122 : block 10122 = true := by decide +kernel
private theorem block_10123 : block 10123 = true := by decide +kernel
private theorem block_10124 : block 10124 = true := by decide +kernel
private theorem block_10125 : block 10125 = true := by decide +kernel
private theorem block_10126 : block 10126 = true := by decide +kernel
private theorem block_10127 : block 10127 = true := by decide +kernel
private theorem block_10128 : block 10128 = true := by decide +kernel
private theorem block_10129 : block 10129 = true := by decide +kernel
private theorem block_10130 : block 10130 = true := by decide +kernel
private theorem block_10131 : block 10131 = true := by decide +kernel
private theorem block_10132 : block 10132 = true := by decide +kernel
private theorem block_10133 : block 10133 = true := by decide +kernel
private theorem block_10134 : block 10134 = true := by decide +kernel
private theorem block_10135 : block 10135 = true := by decide +kernel

theorem checked_S723 (b : ℕ) (hl : 10122 ≤ b) (hh : b < 10136) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10122 ∨ b = 10123 ∨ b = 10124 ∨ b = 10125 ∨ b = 10126 ∨ b = 10127 ∨ b = 10128 ∨ b = 10129 ∨ b = 10130 ∨ b = 10131 ∨ b = 10132 ∨ b = 10133 ∨ b = 10134 ∨ b = 10135 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10122
  · exact block_10123
  · exact block_10124
  · exact block_10125
  · exact block_10126
  · exact block_10127
  · exact block_10128
  · exact block_10129
  · exact block_10130
  · exact block_10131
  · exact block_10132
  · exact block_10133
  · exact block_10134
  · exact block_10135

end BFAsymptotic.ExactNode.CachedNode22
