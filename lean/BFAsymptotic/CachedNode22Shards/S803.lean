import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11242 : block 11242 = true := by decide +kernel
private theorem block_11243 : block 11243 = true := by decide +kernel
private theorem block_11244 : block 11244 = true := by decide +kernel
private theorem block_11245 : block 11245 = true := by decide +kernel
private theorem block_11246 : block 11246 = true := by decide +kernel
private theorem block_11247 : block 11247 = true := by decide +kernel
private theorem block_11248 : block 11248 = true := by decide +kernel
private theorem block_11249 : block 11249 = true := by decide +kernel
private theorem block_11250 : block 11250 = true := by decide +kernel
private theorem block_11251 : block 11251 = true := by decide +kernel
private theorem block_11252 : block 11252 = true := by decide +kernel
private theorem block_11253 : block 11253 = true := by decide +kernel
private theorem block_11254 : block 11254 = true := by decide +kernel
private theorem block_11255 : block 11255 = true := by decide +kernel

theorem checked_S803 (b : ℕ) (hl : 11242 ≤ b) (hh : b < 11256) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11242 ∨ b = 11243 ∨ b = 11244 ∨ b = 11245 ∨ b = 11246 ∨ b = 11247 ∨ b = 11248 ∨ b = 11249 ∨ b = 11250 ∨ b = 11251 ∨ b = 11252 ∨ b = 11253 ∨ b = 11254 ∨ b = 11255 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11242
  · exact block_11243
  · exact block_11244
  · exact block_11245
  · exact block_11246
  · exact block_11247
  · exact block_11248
  · exact block_11249
  · exact block_11250
  · exact block_11251
  · exact block_11252
  · exact block_11253
  · exact block_11254
  · exact block_11255

end BFAsymptotic.ExactNode.CachedNode22
