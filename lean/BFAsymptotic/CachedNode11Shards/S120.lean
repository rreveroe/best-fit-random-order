import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1200 : block 1200 = true := by decide +kernel
private theorem block_1201 : block 1201 = true := by decide +kernel
private theorem block_1202 : block 1202 = true := by decide +kernel
private theorem block_1203 : block 1203 = true := by decide +kernel
private theorem block_1204 : block 1204 = true := by decide +kernel
private theorem block_1205 : block 1205 = true := by decide +kernel
private theorem block_1206 : block 1206 = true := by decide +kernel
private theorem block_1207 : block 1207 = true := by decide +kernel
private theorem block_1208 : block 1208 = true := by decide +kernel
private theorem block_1209 : block 1209 = true := by decide +kernel

theorem checked_S120 (b : ℕ) (hl : 1200 ≤ b) (hh : b < 1210) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 1200 ∨ b = 1201 ∨ b = 1202 ∨ b = 1203 ∨ b = 1204 ∨ b = 1205 ∨ b = 1206 ∨ b = 1207 ∨ b = 1208 ∨ b = 1209 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1200
  · exact block_1201
  · exact block_1202
  · exact block_1203
  · exact block_1204
  · exact block_1205
  · exact block_1206
  · exact block_1207
  · exact block_1208
  · exact block_1209

end BFAsymptotic.ExactNode.CachedNode11
