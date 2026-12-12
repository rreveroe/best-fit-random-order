import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2223 : block 2223 = true := by decide +kernel
private theorem block_2224 : block 2224 = true := by decide +kernel
private theorem block_2225 : block 2225 = true := by decide +kernel
private theorem block_2226 : block 2226 = true := by decide +kernel
private theorem block_2227 : block 2227 = true := by decide +kernel
private theorem block_2228 : block 2228 = true := by decide +kernel
private theorem block_2229 : block 2229 = true := by decide +kernel
private theorem block_2230 : block 2230 = true := by decide +kernel
private theorem block_2231 : block 2231 = true := by decide +kernel

theorem checked_S247 (b : ℕ) (hl : 2223 ≤ b) (hh : b < 2232) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2223 ∨ b = 2224 ∨ b = 2225 ∨ b = 2226 ∨ b = 2227 ∨ b = 2228 ∨ b = 2229 ∨ b = 2230 ∨ b = 2231 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2223
  · exact block_2224
  · exact block_2225
  · exact block_2226
  · exact block_2227
  · exact block_2228
  · exact block_2229
  · exact block_2230
  · exact block_2231

end BFAsymptotic.ExactNode.CachedNode16
