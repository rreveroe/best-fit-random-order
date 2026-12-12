import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9156 : block 9156 = true := by decide +kernel
private theorem block_9157 : block 9157 = true := by decide +kernel
private theorem block_9158 : block 9158 = true := by decide +kernel
private theorem block_9159 : block 9159 = true := by decide +kernel
private theorem block_9160 : block 9160 = true := by decide +kernel
private theorem block_9161 : block 9161 = true := by decide +kernel
private theorem block_9162 : block 9162 = true := by decide +kernel
private theorem block_9163 : block 9163 = true := by decide +kernel
private theorem block_9164 : block 9164 = true := by decide +kernel
private theorem block_9165 : block 9165 = true := by decide +kernel
private theorem block_9166 : block 9166 = true := by decide +kernel
private theorem block_9167 : block 9167 = true := by decide +kernel
private theorem block_9168 : block 9168 = true := by decide +kernel
private theorem block_9169 : block 9169 = true := by decide +kernel

theorem checked_S654 (b : ℕ) (hl : 9156 ≤ b) (hh : b < 9170) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9156 ∨ b = 9157 ∨ b = 9158 ∨ b = 9159 ∨ b = 9160 ∨ b = 9161 ∨ b = 9162 ∨ b = 9163 ∨ b = 9164 ∨ b = 9165 ∨ b = 9166 ∨ b = 9167 ∨ b = 9168 ∨ b = 9169 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9156
  · exact block_9157
  · exact block_9158
  · exact block_9159
  · exact block_9160
  · exact block_9161
  · exact block_9162
  · exact block_9163
  · exact block_9164
  · exact block_9165
  · exact block_9166
  · exact block_9167
  · exact block_9168
  · exact block_9169

end BFAsymptotic.ExactNode.CachedNode22
