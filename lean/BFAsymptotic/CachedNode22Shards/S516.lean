import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7224 : block 7224 = true := by decide +kernel
private theorem block_7225 : block 7225 = true := by decide +kernel
private theorem block_7226 : block 7226 = true := by decide +kernel
private theorem block_7227 : block 7227 = true := by decide +kernel
private theorem block_7228 : block 7228 = true := by decide +kernel
private theorem block_7229 : block 7229 = true := by decide +kernel
private theorem block_7230 : block 7230 = true := by decide +kernel
private theorem block_7231 : block 7231 = true := by decide +kernel
private theorem block_7232 : block 7232 = true := by decide +kernel
private theorem block_7233 : block 7233 = true := by decide +kernel
private theorem block_7234 : block 7234 = true := by decide +kernel
private theorem block_7235 : block 7235 = true := by decide +kernel
private theorem block_7236 : block 7236 = true := by decide +kernel
private theorem block_7237 : block 7237 = true := by decide +kernel

theorem checked_S516 (b : ℕ) (hl : 7224 ≤ b) (hh : b < 7238) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7224 ∨ b = 7225 ∨ b = 7226 ∨ b = 7227 ∨ b = 7228 ∨ b = 7229 ∨ b = 7230 ∨ b = 7231 ∨ b = 7232 ∨ b = 7233 ∨ b = 7234 ∨ b = 7235 ∨ b = 7236 ∨ b = 7237 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7224
  · exact block_7225
  · exact block_7226
  · exact block_7227
  · exact block_7228
  · exact block_7229
  · exact block_7230
  · exact block_7231
  · exact block_7232
  · exact block_7233
  · exact block_7234
  · exact block_7235
  · exact block_7236
  · exact block_7237

end BFAsymptotic.ExactNode.CachedNode22
