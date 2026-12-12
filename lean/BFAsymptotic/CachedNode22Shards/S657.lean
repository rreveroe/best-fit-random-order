import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9198 : block 9198 = true := by decide +kernel
private theorem block_9199 : block 9199 = true := by decide +kernel
private theorem block_9200 : block 9200 = true := by decide +kernel
private theorem block_9201 : block 9201 = true := by decide +kernel
private theorem block_9202 : block 9202 = true := by decide +kernel
private theorem block_9203 : block 9203 = true := by decide +kernel
private theorem block_9204 : block 9204 = true := by decide +kernel
private theorem block_9205 : block 9205 = true := by decide +kernel
private theorem block_9206 : block 9206 = true := by decide +kernel
private theorem block_9207 : block 9207 = true := by decide +kernel
private theorem block_9208 : block 9208 = true := by decide +kernel
private theorem block_9209 : block 9209 = true := by decide +kernel
private theorem block_9210 : block 9210 = true := by decide +kernel
private theorem block_9211 : block 9211 = true := by decide +kernel

theorem checked_S657 (b : ℕ) (hl : 9198 ≤ b) (hh : b < 9212) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9198 ∨ b = 9199 ∨ b = 9200 ∨ b = 9201 ∨ b = 9202 ∨ b = 9203 ∨ b = 9204 ∨ b = 9205 ∨ b = 9206 ∨ b = 9207 ∨ b = 9208 ∨ b = 9209 ∨ b = 9210 ∨ b = 9211 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9198
  · exact block_9199
  · exact block_9200
  · exact block_9201
  · exact block_9202
  · exact block_9203
  · exact block_9204
  · exact block_9205
  · exact block_9206
  · exact block_9207
  · exact block_9208
  · exact block_9209
  · exact block_9210
  · exact block_9211

end BFAsymptotic.ExactNode.CachedNode22
