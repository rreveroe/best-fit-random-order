import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1232 : block 1232 = true := by decide +kernel
private theorem block_1233 : block 1233 = true := by decide +kernel
private theorem block_1234 : block 1234 = true := by decide +kernel
private theorem block_1235 : block 1235 = true := by decide +kernel
private theorem block_1236 : block 1236 = true := by decide +kernel
private theorem block_1237 : block 1237 = true := by decide +kernel
private theorem block_1238 : block 1238 = true := by decide +kernel
private theorem block_1239 : block 1239 = true := by decide +kernel
private theorem block_1240 : block 1240 = true := by decide +kernel
private theorem block_1241 : block 1241 = true := by decide +kernel
private theorem block_1242 : block 1242 = true := by decide +kernel
private theorem block_1243 : block 1243 = true := by decide +kernel
private theorem block_1244 : block 1244 = true := by decide +kernel
private theorem block_1245 : block 1245 = true := by decide +kernel

theorem checked_S088 (b : ℕ) (hl : 1232 ≤ b) (hh : b < 1246) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1232 ∨ b = 1233 ∨ b = 1234 ∨ b = 1235 ∨ b = 1236 ∨ b = 1237 ∨ b = 1238 ∨ b = 1239 ∨ b = 1240 ∨ b = 1241 ∨ b = 1242 ∨ b = 1243 ∨ b = 1244 ∨ b = 1245 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1232
  · exact block_1233
  · exact block_1234
  · exact block_1235
  · exact block_1236
  · exact block_1237
  · exact block_1238
  · exact block_1239
  · exact block_1240
  · exact block_1241
  · exact block_1242
  · exact block_1243
  · exact block_1244
  · exact block_1245

end BFAsymptotic.ExactNode.CachedNode22
