import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1302 : block 1302 = true := by decide +kernel
private theorem block_1303 : block 1303 = true := by decide +kernel
private theorem block_1304 : block 1304 = true := by decide +kernel
private theorem block_1305 : block 1305 = true := by decide +kernel
private theorem block_1306 : block 1306 = true := by decide +kernel
private theorem block_1307 : block 1307 = true := by decide +kernel
private theorem block_1308 : block 1308 = true := by decide +kernel
private theorem block_1309 : block 1309 = true := by decide +kernel
private theorem block_1310 : block 1310 = true := by decide +kernel
private theorem block_1311 : block 1311 = true := by decide +kernel
private theorem block_1312 : block 1312 = true := by decide +kernel
private theorem block_1313 : block 1313 = true := by decide +kernel
private theorem block_1314 : block 1314 = true := by decide +kernel
private theorem block_1315 : block 1315 = true := by decide +kernel

theorem checked_S093 (b : ℕ) (hl : 1302 ≤ b) (hh : b < 1316) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1302 ∨ b = 1303 ∨ b = 1304 ∨ b = 1305 ∨ b = 1306 ∨ b = 1307 ∨ b = 1308 ∨ b = 1309 ∨ b = 1310 ∨ b = 1311 ∨ b = 1312 ∨ b = 1313 ∨ b = 1314 ∨ b = 1315 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1302
  · exact block_1303
  · exact block_1304
  · exact block_1305
  · exact block_1306
  · exact block_1307
  · exact block_1308
  · exact block_1309
  · exact block_1310
  · exact block_1311
  · exact block_1312
  · exact block_1313
  · exact block_1314
  · exact block_1315

end BFAsymptotic.ExactNode.CachedNode22
