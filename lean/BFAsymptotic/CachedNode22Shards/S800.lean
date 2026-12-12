import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11200 : block 11200 = true := by decide +kernel
private theorem block_11201 : block 11201 = true := by decide +kernel
private theorem block_11202 : block 11202 = true := by decide +kernel
private theorem block_11203 : block 11203 = true := by decide +kernel
private theorem block_11204 : block 11204 = true := by decide +kernel
private theorem block_11205 : block 11205 = true := by decide +kernel
private theorem block_11206 : block 11206 = true := by decide +kernel
private theorem block_11207 : block 11207 = true := by decide +kernel
private theorem block_11208 : block 11208 = true := by decide +kernel
private theorem block_11209 : block 11209 = true := by decide +kernel
private theorem block_11210 : block 11210 = true := by decide +kernel
private theorem block_11211 : block 11211 = true := by decide +kernel
private theorem block_11212 : block 11212 = true := by decide +kernel
private theorem block_11213 : block 11213 = true := by decide +kernel

theorem checked_S800 (b : ℕ) (hl : 11200 ≤ b) (hh : b < 11214) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11200 ∨ b = 11201 ∨ b = 11202 ∨ b = 11203 ∨ b = 11204 ∨ b = 11205 ∨ b = 11206 ∨ b = 11207 ∨ b = 11208 ∨ b = 11209 ∨ b = 11210 ∨ b = 11211 ∨ b = 11212 ∨ b = 11213 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11200
  · exact block_11201
  · exact block_11202
  · exact block_11203
  · exact block_11204
  · exact block_11205
  · exact block_11206
  · exact block_11207
  · exact block_11208
  · exact block_11209
  · exact block_11210
  · exact block_11211
  · exact block_11212
  · exact block_11213

end BFAsymptotic.ExactNode.CachedNode22
