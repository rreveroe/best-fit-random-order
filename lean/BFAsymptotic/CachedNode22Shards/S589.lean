import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8246 : block 8246 = true := by decide +kernel
private theorem block_8247 : block 8247 = true := by decide +kernel
private theorem block_8248 : block 8248 = true := by decide +kernel
private theorem block_8249 : block 8249 = true := by decide +kernel
private theorem block_8250 : block 8250 = true := by decide +kernel
private theorem block_8251 : block 8251 = true := by decide +kernel
private theorem block_8252 : block 8252 = true := by decide +kernel
private theorem block_8253 : block 8253 = true := by decide +kernel
private theorem block_8254 : block 8254 = true := by decide +kernel
private theorem block_8255 : block 8255 = true := by decide +kernel
private theorem block_8256 : block 8256 = true := by decide +kernel
private theorem block_8257 : block 8257 = true := by decide +kernel
private theorem block_8258 : block 8258 = true := by decide +kernel
private theorem block_8259 : block 8259 = true := by decide +kernel

theorem checked_S589 (b : ℕ) (hl : 8246 ≤ b) (hh : b < 8260) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8246 ∨ b = 8247 ∨ b = 8248 ∨ b = 8249 ∨ b = 8250 ∨ b = 8251 ∨ b = 8252 ∨ b = 8253 ∨ b = 8254 ∨ b = 8255 ∨ b = 8256 ∨ b = 8257 ∨ b = 8258 ∨ b = 8259 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8246
  · exact block_8247
  · exact block_8248
  · exact block_8249
  · exact block_8250
  · exact block_8251
  · exact block_8252
  · exact block_8253
  · exact block_8254
  · exact block_8255
  · exact block_8256
  · exact block_8257
  · exact block_8258
  · exact block_8259

end BFAsymptotic.ExactNode.CachedNode22
