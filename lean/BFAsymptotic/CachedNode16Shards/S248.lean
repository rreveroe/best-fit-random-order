import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2232 : block 2232 = true := by decide +kernel
private theorem block_2233 : block 2233 = true := by decide +kernel
private theorem block_2234 : block 2234 = true := by decide +kernel
private theorem block_2235 : block 2235 = true := by decide +kernel
private theorem block_2236 : block 2236 = true := by decide +kernel
private theorem block_2237 : block 2237 = true := by decide +kernel
private theorem block_2238 : block 2238 = true := by decide +kernel
private theorem block_2239 : block 2239 = true := by decide +kernel
private theorem block_2240 : block 2240 = true := by decide +kernel

theorem checked_S248 (b : ℕ) (hl : 2232 ≤ b) (hh : b < 2241) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2232 ∨ b = 2233 ∨ b = 2234 ∨ b = 2235 ∨ b = 2236 ∨ b = 2237 ∨ b = 2238 ∨ b = 2239 ∨ b = 2240 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2232
  · exact block_2233
  · exact block_2234
  · exact block_2235
  · exact block_2236
  · exact block_2237
  · exact block_2238
  · exact block_2239
  · exact block_2240

end BFAsymptotic.ExactNode.CachedNode16
