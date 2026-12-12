import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6804 : block 6804 = true := by decide +kernel
private theorem block_6805 : block 6805 = true := by decide +kernel
private theorem block_6806 : block 6806 = true := by decide +kernel
private theorem block_6807 : block 6807 = true := by decide +kernel
private theorem block_6808 : block 6808 = true := by decide +kernel
private theorem block_6809 : block 6809 = true := by decide +kernel
private theorem block_6810 : block 6810 = true := by decide +kernel
private theorem block_6811 : block 6811 = true := by decide +kernel
private theorem block_6812 : block 6812 = true := by decide +kernel
private theorem block_6813 : block 6813 = true := by decide +kernel
private theorem block_6814 : block 6814 = true := by decide +kernel
private theorem block_6815 : block 6815 = true := by decide +kernel
private theorem block_6816 : block 6816 = true := by decide +kernel
private theorem block_6817 : block 6817 = true := by decide +kernel

theorem checked_S486 (b : ℕ) (hl : 6804 ≤ b) (hh : b < 6818) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6804 ∨ b = 6805 ∨ b = 6806 ∨ b = 6807 ∨ b = 6808 ∨ b = 6809 ∨ b = 6810 ∨ b = 6811 ∨ b = 6812 ∨ b = 6813 ∨ b = 6814 ∨ b = 6815 ∨ b = 6816 ∨ b = 6817 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6804
  · exact block_6805
  · exact block_6806
  · exact block_6807
  · exact block_6808
  · exact block_6809
  · exact block_6810
  · exact block_6811
  · exact block_6812
  · exact block_6813
  · exact block_6814
  · exact block_6815
  · exact block_6816
  · exact block_6817

end BFAsymptotic.ExactNode.CachedNode22
