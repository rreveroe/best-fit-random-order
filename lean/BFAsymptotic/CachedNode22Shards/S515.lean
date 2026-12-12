import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7210 : block 7210 = true := by decide +kernel
private theorem block_7211 : block 7211 = true := by decide +kernel
private theorem block_7212 : block 7212 = true := by decide +kernel
private theorem block_7213 : block 7213 = true := by decide +kernel
private theorem block_7214 : block 7214 = true := by decide +kernel
private theorem block_7215 : block 7215 = true := by decide +kernel
private theorem block_7216 : block 7216 = true := by decide +kernel
private theorem block_7217 : block 7217 = true := by decide +kernel
private theorem block_7218 : block 7218 = true := by decide +kernel
private theorem block_7219 : block 7219 = true := by decide +kernel
private theorem block_7220 : block 7220 = true := by decide +kernel
private theorem block_7221 : block 7221 = true := by decide +kernel
private theorem block_7222 : block 7222 = true := by decide +kernel
private theorem block_7223 : block 7223 = true := by decide +kernel

theorem checked_S515 (b : ℕ) (hl : 7210 ≤ b) (hh : b < 7224) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7210 ∨ b = 7211 ∨ b = 7212 ∨ b = 7213 ∨ b = 7214 ∨ b = 7215 ∨ b = 7216 ∨ b = 7217 ∨ b = 7218 ∨ b = 7219 ∨ b = 7220 ∨ b = 7221 ∨ b = 7222 ∨ b = 7223 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7210
  · exact block_7211
  · exact block_7212
  · exact block_7213
  · exact block_7214
  · exact block_7215
  · exact block_7216
  · exact block_7217
  · exact block_7218
  · exact block_7219
  · exact block_7220
  · exact block_7221
  · exact block_7222
  · exact block_7223

end BFAsymptotic.ExactNode.CachedNode22
