import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1230 : block 1230 = true := by decide +kernel
private theorem block_1231 : block 1231 = true := by decide +kernel
private theorem block_1232 : block 1232 = true := by decide +kernel
private theorem block_1233 : block 1233 = true := by decide +kernel
private theorem block_1234 : block 1234 = true := by decide +kernel
private theorem block_1235 : block 1235 = true := by decide +kernel
private theorem block_1236 : block 1236 = true := by decide +kernel
private theorem block_1237 : block 1237 = true := by decide +kernel
private theorem block_1238 : block 1238 = true := by decide +kernel
private theorem block_1239 : block 1239 = true := by decide +kernel

theorem checked_S123 (b : ℕ) (hl : 1230 ≤ b) (hh : b < 1240) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1230 ∨ b = 1231 ∨ b = 1232 ∨ b = 1233 ∨ b = 1234 ∨ b = 1235 ∨ b = 1236 ∨ b = 1237 ∨ b = 1238 ∨ b = 1239 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1230
  · exact block_1231
  · exact block_1232
  · exact block_1233
  · exact block_1234
  · exact block_1235
  · exact block_1236
  · exact block_1237
  · exact block_1238
  · exact block_1239

end BFAsymptotic.ExactNode.CachedNode12
