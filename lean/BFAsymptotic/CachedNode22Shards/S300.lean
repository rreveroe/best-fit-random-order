import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4200 : block 4200 = true := by decide +kernel
private theorem block_4201 : block 4201 = true := by decide +kernel
private theorem block_4202 : block 4202 = true := by decide +kernel
private theorem block_4203 : block 4203 = true := by decide +kernel
private theorem block_4204 : block 4204 = true := by decide +kernel
private theorem block_4205 : block 4205 = true := by decide +kernel
private theorem block_4206 : block 4206 = true := by decide +kernel
private theorem block_4207 : block 4207 = true := by decide +kernel
private theorem block_4208 : block 4208 = true := by decide +kernel
private theorem block_4209 : block 4209 = true := by decide +kernel
private theorem block_4210 : block 4210 = true := by decide +kernel
private theorem block_4211 : block 4211 = true := by decide +kernel
private theorem block_4212 : block 4212 = true := by decide +kernel
private theorem block_4213 : block 4213 = true := by decide +kernel

theorem checked_S300 (b : ℕ) (hl : 4200 ≤ b) (hh : b < 4214) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4200 ∨ b = 4201 ∨ b = 4202 ∨ b = 4203 ∨ b = 4204 ∨ b = 4205 ∨ b = 4206 ∨ b = 4207 ∨ b = 4208 ∨ b = 4209 ∨ b = 4210 ∨ b = 4211 ∨ b = 4212 ∨ b = 4213 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4200
  · exact block_4201
  · exact block_4202
  · exact block_4203
  · exact block_4204
  · exact block_4205
  · exact block_4206
  · exact block_4207
  · exact block_4208
  · exact block_4209
  · exact block_4210
  · exact block_4211
  · exact block_4212
  · exact block_4213

end BFAsymptotic.ExactNode.CachedNode22
