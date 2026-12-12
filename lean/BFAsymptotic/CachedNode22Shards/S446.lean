import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6244 : block 6244 = true := by decide +kernel
private theorem block_6245 : block 6245 = true := by decide +kernel
private theorem block_6246 : block 6246 = true := by decide +kernel
private theorem block_6247 : block 6247 = true := by decide +kernel
private theorem block_6248 : block 6248 = true := by decide +kernel
private theorem block_6249 : block 6249 = true := by decide +kernel
private theorem block_6250 : block 6250 = true := by decide +kernel
private theorem block_6251 : block 6251 = true := by decide +kernel
private theorem block_6252 : block 6252 = true := by decide +kernel
private theorem block_6253 : block 6253 = true := by decide +kernel
private theorem block_6254 : block 6254 = true := by decide +kernel
private theorem block_6255 : block 6255 = true := by decide +kernel
private theorem block_6256 : block 6256 = true := by decide +kernel
private theorem block_6257 : block 6257 = true := by decide +kernel

theorem checked_S446 (b : ℕ) (hl : 6244 ≤ b) (hh : b < 6258) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6244 ∨ b = 6245 ∨ b = 6246 ∨ b = 6247 ∨ b = 6248 ∨ b = 6249 ∨ b = 6250 ∨ b = 6251 ∨ b = 6252 ∨ b = 6253 ∨ b = 6254 ∨ b = 6255 ∨ b = 6256 ∨ b = 6257 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6244
  · exact block_6245
  · exact block_6246
  · exact block_6247
  · exact block_6248
  · exact block_6249
  · exact block_6250
  · exact block_6251
  · exact block_6252
  · exact block_6253
  · exact block_6254
  · exact block_6255
  · exact block_6256
  · exact block_6257

end BFAsymptotic.ExactNode.CachedNode22
