import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8204 : block 8204 = true := by decide +kernel
private theorem block_8205 : block 8205 = true := by decide +kernel
private theorem block_8206 : block 8206 = true := by decide +kernel
private theorem block_8207 : block 8207 = true := by decide +kernel
private theorem block_8208 : block 8208 = true := by decide +kernel
private theorem block_8209 : block 8209 = true := by decide +kernel
private theorem block_8210 : block 8210 = true := by decide +kernel
private theorem block_8211 : block 8211 = true := by decide +kernel
private theorem block_8212 : block 8212 = true := by decide +kernel
private theorem block_8213 : block 8213 = true := by decide +kernel
private theorem block_8214 : block 8214 = true := by decide +kernel
private theorem block_8215 : block 8215 = true := by decide +kernel
private theorem block_8216 : block 8216 = true := by decide +kernel
private theorem block_8217 : block 8217 = true := by decide +kernel

theorem checked_S586 (b : ℕ) (hl : 8204 ≤ b) (hh : b < 8218) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8204 ∨ b = 8205 ∨ b = 8206 ∨ b = 8207 ∨ b = 8208 ∨ b = 8209 ∨ b = 8210 ∨ b = 8211 ∨ b = 8212 ∨ b = 8213 ∨ b = 8214 ∨ b = 8215 ∨ b = 8216 ∨ b = 8217 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8204
  · exact block_8205
  · exact block_8206
  · exact block_8207
  · exact block_8208
  · exact block_8209
  · exact block_8210
  · exact block_8211
  · exact block_8212
  · exact block_8213
  · exact block_8214
  · exact block_8215
  · exact block_8216
  · exact block_8217

end BFAsymptotic.ExactNode.CachedNode22
