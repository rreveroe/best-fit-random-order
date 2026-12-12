import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2214 : block 2214 = true := by decide +kernel
private theorem block_2215 : block 2215 = true := by decide +kernel
private theorem block_2216 : block 2216 = true := by decide +kernel
private theorem block_2217 : block 2217 = true := by decide +kernel
private theorem block_2218 : block 2218 = true := by decide +kernel
private theorem block_2219 : block 2219 = true := by decide +kernel
private theorem block_2220 : block 2220 = true := by decide +kernel
private theorem block_2221 : block 2221 = true := by decide +kernel
private theorem block_2222 : block 2222 = true := by decide +kernel

theorem checked_S246 (b : ℕ) (hl : 2214 ≤ b) (hh : b < 2223) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2214 ∨ b = 2215 ∨ b = 2216 ∨ b = 2217 ∨ b = 2218 ∨ b = 2219 ∨ b = 2220 ∨ b = 2221 ∨ b = 2222 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2214
  · exact block_2215
  · exact block_2216
  · exact block_2217
  · exact block_2218
  · exact block_2219
  · exact block_2220
  · exact block_2221
  · exact block_2222

end BFAsymptotic.ExactNode.CachedNode16
