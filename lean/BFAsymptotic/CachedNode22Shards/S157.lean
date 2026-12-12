import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2198 : block 2198 = true := by decide +kernel
private theorem block_2199 : block 2199 = true := by decide +kernel
private theorem block_2200 : block 2200 = true := by decide +kernel
private theorem block_2201 : block 2201 = true := by decide +kernel
private theorem block_2202 : block 2202 = true := by decide +kernel
private theorem block_2203 : block 2203 = true := by decide +kernel
private theorem block_2204 : block 2204 = true := by decide +kernel
private theorem block_2205 : block 2205 = true := by decide +kernel
private theorem block_2206 : block 2206 = true := by decide +kernel
private theorem block_2207 : block 2207 = true := by decide +kernel
private theorem block_2208 : block 2208 = true := by decide +kernel
private theorem block_2209 : block 2209 = true := by decide +kernel
private theorem block_2210 : block 2210 = true := by decide +kernel
private theorem block_2211 : block 2211 = true := by decide +kernel

theorem checked_S157 (b : ℕ) (hl : 2198 ≤ b) (hh : b < 2212) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2198 ∨ b = 2199 ∨ b = 2200 ∨ b = 2201 ∨ b = 2202 ∨ b = 2203 ∨ b = 2204 ∨ b = 2205 ∨ b = 2206 ∨ b = 2207 ∨ b = 2208 ∨ b = 2209 ∨ b = 2210 ∨ b = 2211 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2198
  · exact block_2199
  · exact block_2200
  · exact block_2201
  · exact block_2202
  · exact block_2203
  · exact block_2204
  · exact block_2205
  · exact block_2206
  · exact block_2207
  · exact block_2208
  · exact block_2209
  · exact block_2210
  · exact block_2211

end BFAsymptotic.ExactNode.CachedNode22
