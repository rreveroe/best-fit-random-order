import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1305 : block 1305 = true := by decide +kernel
private theorem block_1306 : block 1306 = true := by decide +kernel
private theorem block_1307 : block 1307 = true := by decide +kernel
private theorem block_1308 : block 1308 = true := by decide +kernel
private theorem block_1309 : block 1309 = true := by decide +kernel
private theorem block_1310 : block 1310 = true := by decide +kernel
private theorem block_1311 : block 1311 = true := by decide +kernel
private theorem block_1312 : block 1312 = true := by decide +kernel
private theorem block_1313 : block 1313 = true := by decide +kernel

theorem checked_S145 (b : ℕ) (hl : 1305 ≤ b) (hh : b < 1314) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1305 ∨ b = 1306 ∨ b = 1307 ∨ b = 1308 ∨ b = 1309 ∨ b = 1310 ∨ b = 1311 ∨ b = 1312 ∨ b = 1313 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1305
  · exact block_1306
  · exact block_1307
  · exact block_1308
  · exact block_1309
  · exact block_1310
  · exact block_1311
  · exact block_1312
  · exact block_1313

end BFAsymptotic.ExactNode.CachedNode16
