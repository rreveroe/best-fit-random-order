import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8218 : block 8218 = true := by decide +kernel
private theorem block_8219 : block 8219 = true := by decide +kernel
private theorem block_8220 : block 8220 = true := by decide +kernel
private theorem block_8221 : block 8221 = true := by decide +kernel
private theorem block_8222 : block 8222 = true := by decide +kernel
private theorem block_8223 : block 8223 = true := by decide +kernel
private theorem block_8224 : block 8224 = true := by decide +kernel
private theorem block_8225 : block 8225 = true := by decide +kernel
private theorem block_8226 : block 8226 = true := by decide +kernel
private theorem block_8227 : block 8227 = true := by decide +kernel
private theorem block_8228 : block 8228 = true := by decide +kernel
private theorem block_8229 : block 8229 = true := by decide +kernel
private theorem block_8230 : block 8230 = true := by decide +kernel
private theorem block_8231 : block 8231 = true := by decide +kernel

theorem checked_S587 (b : ℕ) (hl : 8218 ≤ b) (hh : b < 8232) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8218 ∨ b = 8219 ∨ b = 8220 ∨ b = 8221 ∨ b = 8222 ∨ b = 8223 ∨ b = 8224 ∨ b = 8225 ∨ b = 8226 ∨ b = 8227 ∨ b = 8228 ∨ b = 8229 ∨ b = 8230 ∨ b = 8231 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8218
  · exact block_8219
  · exact block_8220
  · exact block_8221
  · exact block_8222
  · exact block_8223
  · exact block_8224
  · exact block_8225
  · exact block_8226
  · exact block_8227
  · exact block_8228
  · exact block_8229
  · exact block_8230
  · exact block_8231

end BFAsymptotic.ExactNode.CachedNode22
