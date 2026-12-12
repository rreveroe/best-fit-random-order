import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11298 : block 11298 = true := by decide +kernel
private theorem block_11299 : block 11299 = true := by decide +kernel
private theorem block_11300 : block 11300 = true := by decide +kernel
private theorem block_11301 : block 11301 = true := by decide +kernel
private theorem block_11302 : block 11302 = true := by decide +kernel
private theorem block_11303 : block 11303 = true := by decide +kernel
private theorem block_11304 : block 11304 = true := by decide +kernel
private theorem block_11305 : block 11305 = true := by decide +kernel
private theorem block_11306 : block 11306 = true := by decide +kernel
private theorem block_11307 : block 11307 = true := by decide +kernel
private theorem block_11308 : block 11308 = true := by decide +kernel
private theorem block_11309 : block 11309 = true := by decide +kernel
private theorem block_11310 : block 11310 = true := by decide +kernel
private theorem block_11311 : block 11311 = true := by decide +kernel

theorem checked_S807 (b : ℕ) (hl : 11298 ≤ b) (hh : b < 11312) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11298 ∨ b = 11299 ∨ b = 11300 ∨ b = 11301 ∨ b = 11302 ∨ b = 11303 ∨ b = 11304 ∨ b = 11305 ∨ b = 11306 ∨ b = 11307 ∨ b = 11308 ∨ b = 11309 ∨ b = 11310 ∨ b = 11311 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11298
  · exact block_11299
  · exact block_11300
  · exact block_11301
  · exact block_11302
  · exact block_11303
  · exact block_11304
  · exact block_11305
  · exact block_11306
  · exact block_11307
  · exact block_11308
  · exact block_11309
  · exact block_11310
  · exact block_11311

end BFAsymptotic.ExactNode.CachedNode22
