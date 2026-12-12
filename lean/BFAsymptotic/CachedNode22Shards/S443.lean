import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6202 : block 6202 = true := by decide +kernel
private theorem block_6203 : block 6203 = true := by decide +kernel
private theorem block_6204 : block 6204 = true := by decide +kernel
private theorem block_6205 : block 6205 = true := by decide +kernel
private theorem block_6206 : block 6206 = true := by decide +kernel
private theorem block_6207 : block 6207 = true := by decide +kernel
private theorem block_6208 : block 6208 = true := by decide +kernel
private theorem block_6209 : block 6209 = true := by decide +kernel
private theorem block_6210 : block 6210 = true := by decide +kernel
private theorem block_6211 : block 6211 = true := by decide +kernel
private theorem block_6212 : block 6212 = true := by decide +kernel
private theorem block_6213 : block 6213 = true := by decide +kernel
private theorem block_6214 : block 6214 = true := by decide +kernel
private theorem block_6215 : block 6215 = true := by decide +kernel

theorem checked_S443 (b : ℕ) (hl : 6202 ≤ b) (hh : b < 6216) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6202 ∨ b = 6203 ∨ b = 6204 ∨ b = 6205 ∨ b = 6206 ∨ b = 6207 ∨ b = 6208 ∨ b = 6209 ∨ b = 6210 ∨ b = 6211 ∨ b = 6212 ∨ b = 6213 ∨ b = 6214 ∨ b = 6215 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6202
  · exact block_6203
  · exact block_6204
  · exact block_6205
  · exact block_6206
  · exact block_6207
  · exact block_6208
  · exact block_6209
  · exact block_6210
  · exact block_6211
  · exact block_6212
  · exact block_6213
  · exact block_6214
  · exact block_6215

end BFAsymptotic.ExactNode.CachedNode22
