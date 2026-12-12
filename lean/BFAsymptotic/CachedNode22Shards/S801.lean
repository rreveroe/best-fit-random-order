import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11214 : block 11214 = true := by decide +kernel
private theorem block_11215 : block 11215 = true := by decide +kernel
private theorem block_11216 : block 11216 = true := by decide +kernel
private theorem block_11217 : block 11217 = true := by decide +kernel
private theorem block_11218 : block 11218 = true := by decide +kernel
private theorem block_11219 : block 11219 = true := by decide +kernel
private theorem block_11220 : block 11220 = true := by decide +kernel
private theorem block_11221 : block 11221 = true := by decide +kernel
private theorem block_11222 : block 11222 = true := by decide +kernel
private theorem block_11223 : block 11223 = true := by decide +kernel
private theorem block_11224 : block 11224 = true := by decide +kernel
private theorem block_11225 : block 11225 = true := by decide +kernel
private theorem block_11226 : block 11226 = true := by decide +kernel
private theorem block_11227 : block 11227 = true := by decide +kernel

theorem checked_S801 (b : ℕ) (hl : 11214 ≤ b) (hh : b < 11228) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11214 ∨ b = 11215 ∨ b = 11216 ∨ b = 11217 ∨ b = 11218 ∨ b = 11219 ∨ b = 11220 ∨ b = 11221 ∨ b = 11222 ∨ b = 11223 ∨ b = 11224 ∨ b = 11225 ∨ b = 11226 ∨ b = 11227 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11214
  · exact block_11215
  · exact block_11216
  · exact block_11217
  · exact block_11218
  · exact block_11219
  · exact block_11220
  · exact block_11221
  · exact block_11222
  · exact block_11223
  · exact block_11224
  · exact block_11225
  · exact block_11226
  · exact block_11227

end BFAsymptotic.ExactNode.CachedNode22
