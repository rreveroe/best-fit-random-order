import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8148 : block 8148 = true := by decide +kernel
private theorem block_8149 : block 8149 = true := by decide +kernel
private theorem block_8150 : block 8150 = true := by decide +kernel
private theorem block_8151 : block 8151 = true := by decide +kernel
private theorem block_8152 : block 8152 = true := by decide +kernel
private theorem block_8153 : block 8153 = true := by decide +kernel
private theorem block_8154 : block 8154 = true := by decide +kernel
private theorem block_8155 : block 8155 = true := by decide +kernel
private theorem block_8156 : block 8156 = true := by decide +kernel
private theorem block_8157 : block 8157 = true := by decide +kernel
private theorem block_8158 : block 8158 = true := by decide +kernel
private theorem block_8159 : block 8159 = true := by decide +kernel
private theorem block_8160 : block 8160 = true := by decide +kernel
private theorem block_8161 : block 8161 = true := by decide +kernel

theorem checked_S582 (b : ℕ) (hl : 8148 ≤ b) (hh : b < 8162) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8148 ∨ b = 8149 ∨ b = 8150 ∨ b = 8151 ∨ b = 8152 ∨ b = 8153 ∨ b = 8154 ∨ b = 8155 ∨ b = 8156 ∨ b = 8157 ∨ b = 8158 ∨ b = 8159 ∨ b = 8160 ∨ b = 8161 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8148
  · exact block_8149
  · exact block_8150
  · exact block_8151
  · exact block_8152
  · exact block_8153
  · exact block_8154
  · exact block_8155
  · exact block_8156
  · exact block_8157
  · exact block_8158
  · exact block_8159
  · exact block_8160
  · exact block_8161

end BFAsymptotic.ExactNode.CachedNode22
