import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10248 : block 10248 = true := by decide +kernel
private theorem block_10249 : block 10249 = true := by decide +kernel
private theorem block_10250 : block 10250 = true := by decide +kernel
private theorem block_10251 : block 10251 = true := by decide +kernel
private theorem block_10252 : block 10252 = true := by decide +kernel
private theorem block_10253 : block 10253 = true := by decide +kernel
private theorem block_10254 : block 10254 = true := by decide +kernel
private theorem block_10255 : block 10255 = true := by decide +kernel
private theorem block_10256 : block 10256 = true := by decide +kernel
private theorem block_10257 : block 10257 = true := by decide +kernel
private theorem block_10258 : block 10258 = true := by decide +kernel
private theorem block_10259 : block 10259 = true := by decide +kernel
private theorem block_10260 : block 10260 = true := by decide +kernel
private theorem block_10261 : block 10261 = true := by decide +kernel

theorem checked_S732 (b : ℕ) (hl : 10248 ≤ b) (hh : b < 10262) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10248 ∨ b = 10249 ∨ b = 10250 ∨ b = 10251 ∨ b = 10252 ∨ b = 10253 ∨ b = 10254 ∨ b = 10255 ∨ b = 10256 ∨ b = 10257 ∨ b = 10258 ∨ b = 10259 ∨ b = 10260 ∨ b = 10261 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10248
  · exact block_10249
  · exact block_10250
  · exact block_10251
  · exact block_10252
  · exact block_10253
  · exact block_10254
  · exact block_10255
  · exact block_10256
  · exact block_10257
  · exact block_10258
  · exact block_10259
  · exact block_10260
  · exact block_10261

end BFAsymptotic.ExactNode.CachedNode22
