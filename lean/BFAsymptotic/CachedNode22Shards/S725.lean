import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10150 : block 10150 = true := by decide +kernel
private theorem block_10151 : block 10151 = true := by decide +kernel
private theorem block_10152 : block 10152 = true := by decide +kernel
private theorem block_10153 : block 10153 = true := by decide +kernel
private theorem block_10154 : block 10154 = true := by decide +kernel
private theorem block_10155 : block 10155 = true := by decide +kernel
private theorem block_10156 : block 10156 = true := by decide +kernel
private theorem block_10157 : block 10157 = true := by decide +kernel
private theorem block_10158 : block 10158 = true := by decide +kernel
private theorem block_10159 : block 10159 = true := by decide +kernel
private theorem block_10160 : block 10160 = true := by decide +kernel
private theorem block_10161 : block 10161 = true := by decide +kernel
private theorem block_10162 : block 10162 = true := by decide +kernel
private theorem block_10163 : block 10163 = true := by decide +kernel

theorem checked_S725 (b : ℕ) (hl : 10150 ≤ b) (hh : b < 10164) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10150 ∨ b = 10151 ∨ b = 10152 ∨ b = 10153 ∨ b = 10154 ∨ b = 10155 ∨ b = 10156 ∨ b = 10157 ∨ b = 10158 ∨ b = 10159 ∨ b = 10160 ∨ b = 10161 ∨ b = 10162 ∨ b = 10163 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10150
  · exact block_10151
  · exact block_10152
  · exact block_10153
  · exact block_10154
  · exact block_10155
  · exact block_10156
  · exact block_10157
  · exact block_10158
  · exact block_10159
  · exact block_10160
  · exact block_10161
  · exact block_10162
  · exact block_10163

end BFAsymptotic.ExactNode.CachedNode22
