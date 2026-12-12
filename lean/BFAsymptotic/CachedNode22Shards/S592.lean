import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8288 : block 8288 = true := by decide +kernel
private theorem block_8289 : block 8289 = true := by decide +kernel
private theorem block_8290 : block 8290 = true := by decide +kernel
private theorem block_8291 : block 8291 = true := by decide +kernel
private theorem block_8292 : block 8292 = true := by decide +kernel
private theorem block_8293 : block 8293 = true := by decide +kernel
private theorem block_8294 : block 8294 = true := by decide +kernel
private theorem block_8295 : block 8295 = true := by decide +kernel
private theorem block_8296 : block 8296 = true := by decide +kernel
private theorem block_8297 : block 8297 = true := by decide +kernel
private theorem block_8298 : block 8298 = true := by decide +kernel
private theorem block_8299 : block 8299 = true := by decide +kernel
private theorem block_8300 : block 8300 = true := by decide +kernel
private theorem block_8301 : block 8301 = true := by decide +kernel

theorem checked_S592 (b : ℕ) (hl : 8288 ≤ b) (hh : b < 8302) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8288 ∨ b = 8289 ∨ b = 8290 ∨ b = 8291 ∨ b = 8292 ∨ b = 8293 ∨ b = 8294 ∨ b = 8295 ∨ b = 8296 ∨ b = 8297 ∨ b = 8298 ∨ b = 8299 ∨ b = 8300 ∨ b = 8301 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8288
  · exact block_8289
  · exact block_8290
  · exact block_8291
  · exact block_8292
  · exact block_8293
  · exact block_8294
  · exact block_8295
  · exact block_8296
  · exact block_8297
  · exact block_8298
  · exact block_8299
  · exact block_8300
  · exact block_8301

end BFAsymptotic.ExactNode.CachedNode22
