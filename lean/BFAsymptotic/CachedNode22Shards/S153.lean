import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2142 : block 2142 = true := by decide +kernel
private theorem block_2143 : block 2143 = true := by decide +kernel
private theorem block_2144 : block 2144 = true := by decide +kernel
private theorem block_2145 : block 2145 = true := by decide +kernel
private theorem block_2146 : block 2146 = true := by decide +kernel
private theorem block_2147 : block 2147 = true := by decide +kernel
private theorem block_2148 : block 2148 = true := by decide +kernel
private theorem block_2149 : block 2149 = true := by decide +kernel
private theorem block_2150 : block 2150 = true := by decide +kernel
private theorem block_2151 : block 2151 = true := by decide +kernel
private theorem block_2152 : block 2152 = true := by decide +kernel
private theorem block_2153 : block 2153 = true := by decide +kernel
private theorem block_2154 : block 2154 = true := by decide +kernel
private theorem block_2155 : block 2155 = true := by decide +kernel

theorem checked_S153 (b : ℕ) (hl : 2142 ≤ b) (hh : b < 2156) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2142 ∨ b = 2143 ∨ b = 2144 ∨ b = 2145 ∨ b = 2146 ∨ b = 2147 ∨ b = 2148 ∨ b = 2149 ∨ b = 2150 ∨ b = 2151 ∨ b = 2152 ∨ b = 2153 ∨ b = 2154 ∨ b = 2155 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2142
  · exact block_2143
  · exact block_2144
  · exact block_2145
  · exact block_2146
  · exact block_2147
  · exact block_2148
  · exact block_2149
  · exact block_2150
  · exact block_2151
  · exact block_2152
  · exact block_2153
  · exact block_2154
  · exact block_2155

end BFAsymptotic.ExactNode.CachedNode22
