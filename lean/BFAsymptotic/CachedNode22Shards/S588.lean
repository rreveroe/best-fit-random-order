import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8232 : block 8232 = true := by decide +kernel
private theorem block_8233 : block 8233 = true := by decide +kernel
private theorem block_8234 : block 8234 = true := by decide +kernel
private theorem block_8235 : block 8235 = true := by decide +kernel
private theorem block_8236 : block 8236 = true := by decide +kernel
private theorem block_8237 : block 8237 = true := by decide +kernel
private theorem block_8238 : block 8238 = true := by decide +kernel
private theorem block_8239 : block 8239 = true := by decide +kernel
private theorem block_8240 : block 8240 = true := by decide +kernel
private theorem block_8241 : block 8241 = true := by decide +kernel
private theorem block_8242 : block 8242 = true := by decide +kernel
private theorem block_8243 : block 8243 = true := by decide +kernel
private theorem block_8244 : block 8244 = true := by decide +kernel
private theorem block_8245 : block 8245 = true := by decide +kernel

theorem checked_S588 (b : ℕ) (hl : 8232 ≤ b) (hh : b < 8246) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8232 ∨ b = 8233 ∨ b = 8234 ∨ b = 8235 ∨ b = 8236 ∨ b = 8237 ∨ b = 8238 ∨ b = 8239 ∨ b = 8240 ∨ b = 8241 ∨ b = 8242 ∨ b = 8243 ∨ b = 8244 ∨ b = 8245 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8232
  · exact block_8233
  · exact block_8234
  · exact block_8235
  · exact block_8236
  · exact block_8237
  · exact block_8238
  · exact block_8239
  · exact block_8240
  · exact block_8241
  · exact block_8242
  · exact block_8243
  · exact block_8244
  · exact block_8245

end BFAsymptotic.ExactNode.CachedNode22
