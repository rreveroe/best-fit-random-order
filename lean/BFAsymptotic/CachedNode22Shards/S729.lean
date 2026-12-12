import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10206 : block 10206 = true := by decide +kernel
private theorem block_10207 : block 10207 = true := by decide +kernel
private theorem block_10208 : block 10208 = true := by decide +kernel
private theorem block_10209 : block 10209 = true := by decide +kernel
private theorem block_10210 : block 10210 = true := by decide +kernel
private theorem block_10211 : block 10211 = true := by decide +kernel
private theorem block_10212 : block 10212 = true := by decide +kernel
private theorem block_10213 : block 10213 = true := by decide +kernel
private theorem block_10214 : block 10214 = true := by decide +kernel
private theorem block_10215 : block 10215 = true := by decide +kernel
private theorem block_10216 : block 10216 = true := by decide +kernel
private theorem block_10217 : block 10217 = true := by decide +kernel
private theorem block_10218 : block 10218 = true := by decide +kernel
private theorem block_10219 : block 10219 = true := by decide +kernel

theorem checked_S729 (b : ℕ) (hl : 10206 ≤ b) (hh : b < 10220) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10206 ∨ b = 10207 ∨ b = 10208 ∨ b = 10209 ∨ b = 10210 ∨ b = 10211 ∨ b = 10212 ∨ b = 10213 ∨ b = 10214 ∨ b = 10215 ∨ b = 10216 ∨ b = 10217 ∨ b = 10218 ∨ b = 10219 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10206
  · exact block_10207
  · exact block_10208
  · exact block_10209
  · exact block_10210
  · exact block_10211
  · exact block_10212
  · exact block_10213
  · exact block_10214
  · exact block_10215
  · exact block_10216
  · exact block_10217
  · exact block_10218
  · exact block_10219

end BFAsymptotic.ExactNode.CachedNode22
