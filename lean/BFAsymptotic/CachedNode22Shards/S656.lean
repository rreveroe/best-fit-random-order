import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9184 : block 9184 = true := by decide +kernel
private theorem block_9185 : block 9185 = true := by decide +kernel
private theorem block_9186 : block 9186 = true := by decide +kernel
private theorem block_9187 : block 9187 = true := by decide +kernel
private theorem block_9188 : block 9188 = true := by decide +kernel
private theorem block_9189 : block 9189 = true := by decide +kernel
private theorem block_9190 : block 9190 = true := by decide +kernel
private theorem block_9191 : block 9191 = true := by decide +kernel
private theorem block_9192 : block 9192 = true := by decide +kernel
private theorem block_9193 : block 9193 = true := by decide +kernel
private theorem block_9194 : block 9194 = true := by decide +kernel
private theorem block_9195 : block 9195 = true := by decide +kernel
private theorem block_9196 : block 9196 = true := by decide +kernel
private theorem block_9197 : block 9197 = true := by decide +kernel

theorem checked_S656 (b : ℕ) (hl : 9184 ≤ b) (hh : b < 9198) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9184 ∨ b = 9185 ∨ b = 9186 ∨ b = 9187 ∨ b = 9188 ∨ b = 9189 ∨ b = 9190 ∨ b = 9191 ∨ b = 9192 ∨ b = 9193 ∨ b = 9194 ∨ b = 9195 ∨ b = 9196 ∨ b = 9197 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9184
  · exact block_9185
  · exact block_9186
  · exact block_9187
  · exact block_9188
  · exact block_9189
  · exact block_9190
  · exact block_9191
  · exact block_9192
  · exact block_9193
  · exact block_9194
  · exact block_9195
  · exact block_9196
  · exact block_9197

end BFAsymptotic.ExactNode.CachedNode22
