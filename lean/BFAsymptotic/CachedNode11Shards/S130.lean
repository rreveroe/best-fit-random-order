import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1300 : block 1300 = true := by decide +kernel
private theorem block_1301 : block 1301 = true := by decide +kernel
private theorem block_1302 : block 1302 = true := by decide +kernel
private theorem block_1303 : block 1303 = true := by decide +kernel
private theorem block_1304 : block 1304 = true := by decide +kernel
private theorem block_1305 : block 1305 = true := by decide +kernel
private theorem block_1306 : block 1306 = true := by decide +kernel
private theorem block_1307 : block 1307 = true := by decide +kernel
private theorem block_1308 : block 1308 = true := by decide +kernel
private theorem block_1309 : block 1309 = true := by decide +kernel

theorem checked_S130 (b : ℕ) (hl : 1300 ≤ b) (hh : b < 1310) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 1300 ∨ b = 1301 ∨ b = 1302 ∨ b = 1303 ∨ b = 1304 ∨ b = 1305 ∨ b = 1306 ∨ b = 1307 ∨ b = 1308 ∨ b = 1309 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1300
  · exact block_1301
  · exact block_1302
  · exact block_1303
  · exact block_1304
  · exact block_1305
  · exact block_1306
  · exact block_1307
  · exact block_1308
  · exact block_1309

end BFAsymptotic.ExactNode.CachedNode11
