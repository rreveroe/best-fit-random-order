import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3206 : block 3206 = true := by decide +kernel
private theorem block_3207 : block 3207 = true := by decide +kernel
private theorem block_3208 : block 3208 = true := by decide +kernel
private theorem block_3209 : block 3209 = true := by decide +kernel
private theorem block_3210 : block 3210 = true := by decide +kernel
private theorem block_3211 : block 3211 = true := by decide +kernel
private theorem block_3212 : block 3212 = true := by decide +kernel
private theorem block_3213 : block 3213 = true := by decide +kernel
private theorem block_3214 : block 3214 = true := by decide +kernel
private theorem block_3215 : block 3215 = true := by decide +kernel
private theorem block_3216 : block 3216 = true := by decide +kernel
private theorem block_3217 : block 3217 = true := by decide +kernel
private theorem block_3218 : block 3218 = true := by decide +kernel
private theorem block_3219 : block 3219 = true := by decide +kernel

theorem checked_S229 (b : ℕ) (hl : 3206 ≤ b) (hh : b < 3220) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3206 ∨ b = 3207 ∨ b = 3208 ∨ b = 3209 ∨ b = 3210 ∨ b = 3211 ∨ b = 3212 ∨ b = 3213 ∨ b = 3214 ∨ b = 3215 ∨ b = 3216 ∨ b = 3217 ∨ b = 3218 ∨ b = 3219 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3206
  · exact block_3207
  · exact block_3208
  · exact block_3209
  · exact block_3210
  · exact block_3211
  · exact block_3212
  · exact block_3213
  · exact block_3214
  · exact block_3215
  · exact block_3216
  · exact block_3217
  · exact block_3218
  · exact block_3219

end BFAsymptotic.ExactNode.CachedNode22
