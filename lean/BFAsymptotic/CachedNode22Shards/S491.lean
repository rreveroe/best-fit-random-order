import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6874 : block 6874 = true := by decide +kernel
private theorem block_6875 : block 6875 = true := by decide +kernel
private theorem block_6876 : block 6876 = true := by decide +kernel
private theorem block_6877 : block 6877 = true := by decide +kernel
private theorem block_6878 : block 6878 = true := by decide +kernel
private theorem block_6879 : block 6879 = true := by decide +kernel
private theorem block_6880 : block 6880 = true := by decide +kernel
private theorem block_6881 : block 6881 = true := by decide +kernel
private theorem block_6882 : block 6882 = true := by decide +kernel
private theorem block_6883 : block 6883 = true := by decide +kernel
private theorem block_6884 : block 6884 = true := by decide +kernel
private theorem block_6885 : block 6885 = true := by decide +kernel
private theorem block_6886 : block 6886 = true := by decide +kernel
private theorem block_6887 : block 6887 = true := by decide +kernel

theorem checked_S491 (b : ℕ) (hl : 6874 ≤ b) (hh : b < 6888) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6874 ∨ b = 6875 ∨ b = 6876 ∨ b = 6877 ∨ b = 6878 ∨ b = 6879 ∨ b = 6880 ∨ b = 6881 ∨ b = 6882 ∨ b = 6883 ∨ b = 6884 ∨ b = 6885 ∨ b = 6886 ∨ b = 6887 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6874
  · exact block_6875
  · exact block_6876
  · exact block_6877
  · exact block_6878
  · exact block_6879
  · exact block_6880
  · exact block_6881
  · exact block_6882
  · exact block_6883
  · exact block_6884
  · exact block_6885
  · exact block_6886
  · exact block_6887

end BFAsymptotic.ExactNode.CachedNode22
