import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6146 : block 6146 = true := by decide +kernel
private theorem block_6147 : block 6147 = true := by decide +kernel
private theorem block_6148 : block 6148 = true := by decide +kernel
private theorem block_6149 : block 6149 = true := by decide +kernel
private theorem block_6150 : block 6150 = true := by decide +kernel
private theorem block_6151 : block 6151 = true := by decide +kernel
private theorem block_6152 : block 6152 = true := by decide +kernel
private theorem block_6153 : block 6153 = true := by decide +kernel
private theorem block_6154 : block 6154 = true := by decide +kernel
private theorem block_6155 : block 6155 = true := by decide +kernel
private theorem block_6156 : block 6156 = true := by decide +kernel
private theorem block_6157 : block 6157 = true := by decide +kernel
private theorem block_6158 : block 6158 = true := by decide +kernel
private theorem block_6159 : block 6159 = true := by decide +kernel

theorem checked_S439 (b : ℕ) (hl : 6146 ≤ b) (hh : b < 6160) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6146 ∨ b = 6147 ∨ b = 6148 ∨ b = 6149 ∨ b = 6150 ∨ b = 6151 ∨ b = 6152 ∨ b = 6153 ∨ b = 6154 ∨ b = 6155 ∨ b = 6156 ∨ b = 6157 ∨ b = 6158 ∨ b = 6159 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6146
  · exact block_6147
  · exact block_6148
  · exact block_6149
  · exact block_6150
  · exact block_6151
  · exact block_6152
  · exact block_6153
  · exact block_6154
  · exact block_6155
  · exact block_6156
  · exact block_6157
  · exact block_6158
  · exact block_6159

end BFAsymptotic.ExactNode.CachedNode22
