import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2156 : block 2156 = true := by decide +kernel
private theorem block_2157 : block 2157 = true := by decide +kernel
private theorem block_2158 : block 2158 = true := by decide +kernel
private theorem block_2159 : block 2159 = true := by decide +kernel
private theorem block_2160 : block 2160 = true := by decide +kernel
private theorem block_2161 : block 2161 = true := by decide +kernel
private theorem block_2162 : block 2162 = true := by decide +kernel
private theorem block_2163 : block 2163 = true := by decide +kernel
private theorem block_2164 : block 2164 = true := by decide +kernel
private theorem block_2165 : block 2165 = true := by decide +kernel
private theorem block_2166 : block 2166 = true := by decide +kernel
private theorem block_2167 : block 2167 = true := by decide +kernel
private theorem block_2168 : block 2168 = true := by decide +kernel
private theorem block_2169 : block 2169 = true := by decide +kernel

theorem checked_S154 (b : ℕ) (hl : 2156 ≤ b) (hh : b < 2170) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2156 ∨ b = 2157 ∨ b = 2158 ∨ b = 2159 ∨ b = 2160 ∨ b = 2161 ∨ b = 2162 ∨ b = 2163 ∨ b = 2164 ∨ b = 2165 ∨ b = 2166 ∨ b = 2167 ∨ b = 2168 ∨ b = 2169 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2156
  · exact block_2157
  · exact block_2158
  · exact block_2159
  · exact block_2160
  · exact block_2161
  · exact block_2162
  · exact block_2163
  · exact block_2164
  · exact block_2165
  · exact block_2166
  · exact block_2167
  · exact block_2168
  · exact block_2169

end BFAsymptotic.ExactNode.CachedNode22
