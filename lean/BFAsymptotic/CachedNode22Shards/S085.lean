import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1190 : block 1190 = true := by decide +kernel
private theorem block_1191 : block 1191 = true := by decide +kernel
private theorem block_1192 : block 1192 = true := by decide +kernel
private theorem block_1193 : block 1193 = true := by decide +kernel
private theorem block_1194 : block 1194 = true := by decide +kernel
private theorem block_1195 : block 1195 = true := by decide +kernel
private theorem block_1196 : block 1196 = true := by decide +kernel
private theorem block_1197 : block 1197 = true := by decide +kernel
private theorem block_1198 : block 1198 = true := by decide +kernel
private theorem block_1199 : block 1199 = true := by decide +kernel
private theorem block_1200 : block 1200 = true := by decide +kernel
private theorem block_1201 : block 1201 = true := by decide +kernel
private theorem block_1202 : block 1202 = true := by decide +kernel
private theorem block_1203 : block 1203 = true := by decide +kernel

theorem checked_S085 (b : ℕ) (hl : 1190 ≤ b) (hh : b < 1204) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1190 ∨ b = 1191 ∨ b = 1192 ∨ b = 1193 ∨ b = 1194 ∨ b = 1195 ∨ b = 1196 ∨ b = 1197 ∨ b = 1198 ∨ b = 1199 ∨ b = 1200 ∨ b = 1201 ∨ b = 1202 ∨ b = 1203 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1190
  · exact block_1191
  · exact block_1192
  · exact block_1193
  · exact block_1194
  · exact block_1195
  · exact block_1196
  · exact block_1197
  · exact block_1198
  · exact block_1199
  · exact block_1200
  · exact block_1201
  · exact block_1202
  · exact block_1203

end BFAsymptotic.ExactNode.CachedNode22
