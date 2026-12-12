import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3618 : block 3618 = true := by decide +kernel
private theorem block_3619 : block 3619 = true := by decide +kernel
private theorem block_3620 : block 3620 = true := by decide +kernel
private theorem block_3621 : block 3621 = true := by decide +kernel
private theorem block_3622 : block 3622 = true := by decide +kernel
private theorem block_3623 : block 3623 = true := by decide +kernel
private theorem block_3624 : block 3624 = true := by decide +kernel
private theorem block_3625 : block 3625 = true := by decide +kernel
private theorem block_3626 : block 3626 = true := by decide +kernel

theorem checked_S402 (b : ℕ) (hl : 3618 ≤ b) (hh : b < 3627) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3618 ∨ b = 3619 ∨ b = 3620 ∨ b = 3621 ∨ b = 3622 ∨ b = 3623 ∨ b = 3624 ∨ b = 3625 ∨ b = 3626 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3618
  · exact block_3619
  · exact block_3620
  · exact block_3621
  · exact block_3622
  · exact block_3623
  · exact block_3624
  · exact block_3625
  · exact block_3626

end BFAsymptotic.ExactNode.CachedNode16
