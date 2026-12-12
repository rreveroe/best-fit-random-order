import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_909 : block 909 = true := by decide +kernel
private theorem block_910 : block 910 = true := by decide +kernel
private theorem block_911 : block 911 = true := by decide +kernel
private theorem block_912 : block 912 = true := by decide +kernel
private theorem block_913 : block 913 = true := by decide +kernel
private theorem block_914 : block 914 = true := by decide +kernel
private theorem block_915 : block 915 = true := by decide +kernel
private theorem block_916 : block 916 = true := by decide +kernel
private theorem block_917 : block 917 = true := by decide +kernel

theorem checked_S101 (b : ℕ) (hl : 909 ≤ b) (hh : b < 918) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 909 ∨ b = 910 ∨ b = 911 ∨ b = 912 ∨ b = 913 ∨ b = 914 ∨ b = 915 ∨ b = 916 ∨ b = 917 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_909
  · exact block_910
  · exact block_911
  · exact block_912
  · exact block_913
  · exact block_914
  · exact block_915
  · exact block_916
  · exact block_917

end BFAsymptotic.ExactNode.CachedNode16
