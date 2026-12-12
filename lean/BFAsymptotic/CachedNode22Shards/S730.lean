import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10220 : block 10220 = true := by decide +kernel
private theorem block_10221 : block 10221 = true := by decide +kernel
private theorem block_10222 : block 10222 = true := by decide +kernel
private theorem block_10223 : block 10223 = true := by decide +kernel
private theorem block_10224 : block 10224 = true := by decide +kernel
private theorem block_10225 : block 10225 = true := by decide +kernel
private theorem block_10226 : block 10226 = true := by decide +kernel
private theorem block_10227 : block 10227 = true := by decide +kernel
private theorem block_10228 : block 10228 = true := by decide +kernel
private theorem block_10229 : block 10229 = true := by decide +kernel
private theorem block_10230 : block 10230 = true := by decide +kernel
private theorem block_10231 : block 10231 = true := by decide +kernel
private theorem block_10232 : block 10232 = true := by decide +kernel
private theorem block_10233 : block 10233 = true := by decide +kernel

theorem checked_S730 (b : ℕ) (hl : 10220 ≤ b) (hh : b < 10234) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10220 ∨ b = 10221 ∨ b = 10222 ∨ b = 10223 ∨ b = 10224 ∨ b = 10225 ∨ b = 10226 ∨ b = 10227 ∨ b = 10228 ∨ b = 10229 ∨ b = 10230 ∨ b = 10231 ∨ b = 10232 ∨ b = 10233 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10220
  · exact block_10221
  · exact block_10222
  · exact block_10223
  · exact block_10224
  · exact block_10225
  · exact block_10226
  · exact block_10227
  · exact block_10228
  · exact block_10229
  · exact block_10230
  · exact block_10231
  · exact block_10232
  · exact block_10233

end BFAsymptotic.ExactNode.CachedNode22
