import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6132 : block 6132 = true := by decide +kernel
private theorem block_6133 : block 6133 = true := by decide +kernel
private theorem block_6134 : block 6134 = true := by decide +kernel
private theorem block_6135 : block 6135 = true := by decide +kernel
private theorem block_6136 : block 6136 = true := by decide +kernel
private theorem block_6137 : block 6137 = true := by decide +kernel
private theorem block_6138 : block 6138 = true := by decide +kernel
private theorem block_6139 : block 6139 = true := by decide +kernel
private theorem block_6140 : block 6140 = true := by decide +kernel
private theorem block_6141 : block 6141 = true := by decide +kernel
private theorem block_6142 : block 6142 = true := by decide +kernel
private theorem block_6143 : block 6143 = true := by decide +kernel
private theorem block_6144 : block 6144 = true := by decide +kernel
private theorem block_6145 : block 6145 = true := by decide +kernel

theorem checked_S438 (b : ℕ) (hl : 6132 ≤ b) (hh : b < 6146) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6132 ∨ b = 6133 ∨ b = 6134 ∨ b = 6135 ∨ b = 6136 ∨ b = 6137 ∨ b = 6138 ∨ b = 6139 ∨ b = 6140 ∨ b = 6141 ∨ b = 6142 ∨ b = 6143 ∨ b = 6144 ∨ b = 6145 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6132
  · exact block_6133
  · exact block_6134
  · exact block_6135
  · exact block_6136
  · exact block_6137
  · exact block_6138
  · exact block_6139
  · exact block_6140
  · exact block_6141
  · exact block_6142
  · exact block_6143
  · exact block_6144
  · exact block_6145

end BFAsymptotic.ExactNode.CachedNode22
