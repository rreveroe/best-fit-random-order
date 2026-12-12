import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7126 : block 7126 = true := by decide +kernel
private theorem block_7127 : block 7127 = true := by decide +kernel
private theorem block_7128 : block 7128 = true := by decide +kernel
private theorem block_7129 : block 7129 = true := by decide +kernel
private theorem block_7130 : block 7130 = true := by decide +kernel
private theorem block_7131 : block 7131 = true := by decide +kernel
private theorem block_7132 : block 7132 = true := by decide +kernel
private theorem block_7133 : block 7133 = true := by decide +kernel
private theorem block_7134 : block 7134 = true := by decide +kernel
private theorem block_7135 : block 7135 = true := by decide +kernel
private theorem block_7136 : block 7136 = true := by decide +kernel
private theorem block_7137 : block 7137 = true := by decide +kernel
private theorem block_7138 : block 7138 = true := by decide +kernel
private theorem block_7139 : block 7139 = true := by decide +kernel

theorem checked_S509 (b : ℕ) (hl : 7126 ≤ b) (hh : b < 7140) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7126 ∨ b = 7127 ∨ b = 7128 ∨ b = 7129 ∨ b = 7130 ∨ b = 7131 ∨ b = 7132 ∨ b = 7133 ∨ b = 7134 ∨ b = 7135 ∨ b = 7136 ∨ b = 7137 ∨ b = 7138 ∨ b = 7139 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7126
  · exact block_7127
  · exact block_7128
  · exact block_7129
  · exact block_7130
  · exact block_7131
  · exact block_7132
  · exact block_7133
  · exact block_7134
  · exact block_7135
  · exact block_7136
  · exact block_7137
  · exact block_7138
  · exact block_7139

end BFAsymptotic.ExactNode.CachedNode22
