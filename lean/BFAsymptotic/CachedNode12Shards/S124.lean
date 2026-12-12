import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1240 : block 1240 = true := by decide +kernel
private theorem block_1241 : block 1241 = true := by decide +kernel
private theorem block_1242 : block 1242 = true := by decide +kernel
private theorem block_1243 : block 1243 = true := by decide +kernel
private theorem block_1244 : block 1244 = true := by decide +kernel
private theorem block_1245 : block 1245 = true := by decide +kernel
private theorem block_1246 : block 1246 = true := by decide +kernel
private theorem block_1247 : block 1247 = true := by decide +kernel
private theorem block_1248 : block 1248 = true := by decide +kernel
private theorem block_1249 : block 1249 = true := by decide +kernel

theorem checked_S124 (b : ℕ) (hl : 1240 ≤ b) (hh : b < 1250) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1240 ∨ b = 1241 ∨ b = 1242 ∨ b = 1243 ∨ b = 1244 ∨ b = 1245 ∨ b = 1246 ∨ b = 1247 ∨ b = 1248 ∨ b = 1249 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1240
  · exact block_1241
  · exact block_1242
  · exact block_1243
  · exact block_1244
  · exact block_1245
  · exact block_1246
  · exact block_1247
  · exact block_1248
  · exact block_1249

end BFAsymptotic.ExactNode.CachedNode12
