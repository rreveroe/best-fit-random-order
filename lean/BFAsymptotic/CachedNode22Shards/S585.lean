import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8190 : block 8190 = true := by decide +kernel
private theorem block_8191 : block 8191 = true := by decide +kernel
private theorem block_8192 : block 8192 = true := by decide +kernel
private theorem block_8193 : block 8193 = true := by decide +kernel
private theorem block_8194 : block 8194 = true := by decide +kernel
private theorem block_8195 : block 8195 = true := by decide +kernel
private theorem block_8196 : block 8196 = true := by decide +kernel
private theorem block_8197 : block 8197 = true := by decide +kernel
private theorem block_8198 : block 8198 = true := by decide +kernel
private theorem block_8199 : block 8199 = true := by decide +kernel
private theorem block_8200 : block 8200 = true := by decide +kernel
private theorem block_8201 : block 8201 = true := by decide +kernel
private theorem block_8202 : block 8202 = true := by decide +kernel
private theorem block_8203 : block 8203 = true := by decide +kernel

theorem checked_S585 (b : ℕ) (hl : 8190 ≤ b) (hh : b < 8204) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8190 ∨ b = 8191 ∨ b = 8192 ∨ b = 8193 ∨ b = 8194 ∨ b = 8195 ∨ b = 8196 ∨ b = 8197 ∨ b = 8198 ∨ b = 8199 ∨ b = 8200 ∨ b = 8201 ∨ b = 8202 ∨ b = 8203 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8190
  · exact block_8191
  · exact block_8192
  · exact block_8193
  · exact block_8194
  · exact block_8195
  · exact block_8196
  · exact block_8197
  · exact block_8198
  · exact block_8199
  · exact block_8200
  · exact block_8201
  · exact block_8202
  · exact block_8203

end BFAsymptotic.ExactNode.CachedNode22
