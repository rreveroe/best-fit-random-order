import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10192 : block 10192 = true := by decide +kernel
private theorem block_10193 : block 10193 = true := by decide +kernel
private theorem block_10194 : block 10194 = true := by decide +kernel
private theorem block_10195 : block 10195 = true := by decide +kernel
private theorem block_10196 : block 10196 = true := by decide +kernel
private theorem block_10197 : block 10197 = true := by decide +kernel
private theorem block_10198 : block 10198 = true := by decide +kernel
private theorem block_10199 : block 10199 = true := by decide +kernel
private theorem block_10200 : block 10200 = true := by decide +kernel
private theorem block_10201 : block 10201 = true := by decide +kernel
private theorem block_10202 : block 10202 = true := by decide +kernel
private theorem block_10203 : block 10203 = true := by decide +kernel
private theorem block_10204 : block 10204 = true := by decide +kernel
private theorem block_10205 : block 10205 = true := by decide +kernel

theorem checked_S728 (b : ℕ) (hl : 10192 ≤ b) (hh : b < 10206) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10192 ∨ b = 10193 ∨ b = 10194 ∨ b = 10195 ∨ b = 10196 ∨ b = 10197 ∨ b = 10198 ∨ b = 10199 ∨ b = 10200 ∨ b = 10201 ∨ b = 10202 ∨ b = 10203 ∨ b = 10204 ∨ b = 10205 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10192
  · exact block_10193
  · exact block_10194
  · exact block_10195
  · exact block_10196
  · exact block_10197
  · exact block_10198
  · exact block_10199
  · exact block_10200
  · exact block_10201
  · exact block_10202
  · exact block_10203
  · exact block_10204
  · exact block_10205

end BFAsymptotic.ExactNode.CachedNode22
