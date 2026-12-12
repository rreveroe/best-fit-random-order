import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2187 : block 2187 = true := by decide +kernel
private theorem block_2188 : block 2188 = true := by decide +kernel
private theorem block_2189 : block 2189 = true := by decide +kernel
private theorem block_2190 : block 2190 = true := by decide +kernel
private theorem block_2191 : block 2191 = true := by decide +kernel
private theorem block_2192 : block 2192 = true := by decide +kernel
private theorem block_2193 : block 2193 = true := by decide +kernel
private theorem block_2194 : block 2194 = true := by decide +kernel
private theorem block_2195 : block 2195 = true := by decide +kernel

theorem checked_S243 (b : ℕ) (hl : 2187 ≤ b) (hh : b < 2196) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2187 ∨ b = 2188 ∨ b = 2189 ∨ b = 2190 ∨ b = 2191 ∨ b = 2192 ∨ b = 2193 ∨ b = 2194 ∨ b = 2195 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2187
  · exact block_2188
  · exact block_2189
  · exact block_2190
  · exact block_2191
  · exact block_2192
  · exact block_2193
  · exact block_2194
  · exact block_2195

end BFAsymptotic.ExactNode.CachedNode16
