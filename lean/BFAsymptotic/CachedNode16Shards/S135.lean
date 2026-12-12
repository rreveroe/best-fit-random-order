import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1215 : block 1215 = true := by decide +kernel
private theorem block_1216 : block 1216 = true := by decide +kernel
private theorem block_1217 : block 1217 = true := by decide +kernel
private theorem block_1218 : block 1218 = true := by decide +kernel
private theorem block_1219 : block 1219 = true := by decide +kernel
private theorem block_1220 : block 1220 = true := by decide +kernel
private theorem block_1221 : block 1221 = true := by decide +kernel
private theorem block_1222 : block 1222 = true := by decide +kernel
private theorem block_1223 : block 1223 = true := by decide +kernel

theorem checked_S135 (b : ℕ) (hl : 1215 ≤ b) (hh : b < 1224) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1215 ∨ b = 1216 ∨ b = 1217 ∨ b = 1218 ∨ b = 1219 ∨ b = 1220 ∨ b = 1221 ∨ b = 1222 ∨ b = 1223 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1215
  · exact block_1216
  · exact block_1217
  · exact block_1218
  · exact block_1219
  · exact block_1220
  · exact block_1221
  · exact block_1222
  · exact block_1223

end BFAsymptotic.ExactNode.CachedNode16
