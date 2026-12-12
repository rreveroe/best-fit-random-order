import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2151 : block 2151 = true := by decide +kernel
private theorem block_2152 : block 2152 = true := by decide +kernel
private theorem block_2153 : block 2153 = true := by decide +kernel
private theorem block_2154 : block 2154 = true := by decide +kernel
private theorem block_2155 : block 2155 = true := by decide +kernel
private theorem block_2156 : block 2156 = true := by decide +kernel
private theorem block_2157 : block 2157 = true := by decide +kernel
private theorem block_2158 : block 2158 = true := by decide +kernel
private theorem block_2159 : block 2159 = true := by decide +kernel

theorem checked_S239 (b : ℕ) (hl : 2151 ≤ b) (hh : b < 2160) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2151 ∨ b = 2152 ∨ b = 2153 ∨ b = 2154 ∨ b = 2155 ∨ b = 2156 ∨ b = 2157 ∨ b = 2158 ∨ b = 2159 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2151
  · exact block_2152
  · exact block_2153
  · exact block_2154
  · exact block_2155
  · exact block_2156
  · exact block_2157
  · exact block_2158
  · exact block_2159

end BFAsymptotic.ExactNode.CachedNode16
