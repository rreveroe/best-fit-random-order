import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4302 : block 4302 = true := by decide +kernel
private theorem block_4303 : block 4303 = true := by decide +kernel
private theorem block_4304 : block 4304 = true := by decide +kernel
private theorem block_4305 : block 4305 = true := by decide +kernel
private theorem block_4306 : block 4306 = true := by decide +kernel
private theorem block_4307 : block 4307 = true := by decide +kernel
private theorem block_4308 : block 4308 = true := by decide +kernel
private theorem block_4309 : block 4309 = true := by decide +kernel
private theorem block_4310 : block 4310 = true := by decide +kernel

theorem checked_S478 (b : ℕ) (hl : 4302 ≤ b) (hh : b < 4311) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4302 ∨ b = 4303 ∨ b = 4304 ∨ b = 4305 ∨ b = 4306 ∨ b = 4307 ∨ b = 4308 ∨ b = 4309 ∨ b = 4310 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4302
  · exact block_4303
  · exact block_4304
  · exact block_4305
  · exact block_4306
  · exact block_4307
  · exact block_4308
  · exact block_4309
  · exact block_4310

end BFAsymptotic.ExactNode.CachedNode16
