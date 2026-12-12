import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3612 : block 3612 = true := by decide +kernel
private theorem block_3613 : block 3613 = true := by decide +kernel
private theorem block_3614 : block 3614 = true := by decide +kernel
private theorem block_3615 : block 3615 = true := by decide +kernel
private theorem block_3616 : block 3616 = true := by decide +kernel
private theorem block_3617 : block 3617 = true := by decide +kernel
private theorem block_3618 : block 3618 = true := by decide +kernel
private theorem block_3619 : block 3619 = true := by decide +kernel
private theorem block_3620 : block 3620 = true := by decide +kernel
private theorem block_3621 : block 3621 = true := by decide +kernel
private theorem block_3622 : block 3622 = true := by decide +kernel
private theorem block_3623 : block 3623 = true := by decide +kernel
private theorem block_3624 : block 3624 = true := by decide +kernel
private theorem block_3625 : block 3625 = true := by decide +kernel

theorem checked_S258 (b : ℕ) (hl : 3612 ≤ b) (hh : b < 3626) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3612 ∨ b = 3613 ∨ b = 3614 ∨ b = 3615 ∨ b = 3616 ∨ b = 3617 ∨ b = 3618 ∨ b = 3619 ∨ b = 3620 ∨ b = 3621 ∨ b = 3622 ∨ b = 3623 ∨ b = 3624 ∨ b = 3625 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3612
  · exact block_3613
  · exact block_3614
  · exact block_3615
  · exact block_3616
  · exact block_3617
  · exact block_3618
  · exact block_3619
  · exact block_3620
  · exact block_3621
  · exact block_3622
  · exact block_3623
  · exact block_3624
  · exact block_3625

end BFAsymptotic.ExactNode.CachedNode22
