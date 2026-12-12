import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_868 : block 868 = true := by decide +kernel
private theorem block_869 : block 869 = true := by decide +kernel
private theorem block_870 : block 870 = true := by decide +kernel
private theorem block_871 : block 871 = true := by decide +kernel
private theorem block_872 : block 872 = true := by decide +kernel
private theorem block_873 : block 873 = true := by decide +kernel
private theorem block_874 : block 874 = true := by decide +kernel
private theorem block_875 : block 875 = true := by decide +kernel
private theorem block_876 : block 876 = true := by decide +kernel
private theorem block_877 : block 877 = true := by decide +kernel
private theorem block_878 : block 878 = true := by decide +kernel
private theorem block_879 : block 879 = true := by decide +kernel
private theorem block_880 : block 880 = true := by decide +kernel
private theorem block_881 : block 881 = true := by decide +kernel

theorem checked_S062 (b : ℕ) (hl : 868 ≤ b) (hh : b < 882) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 868 ∨ b = 869 ∨ b = 870 ∨ b = 871 ∨ b = 872 ∨ b = 873 ∨ b = 874 ∨ b = 875 ∨ b = 876 ∨ b = 877 ∨ b = 878 ∨ b = 879 ∨ b = 880 ∨ b = 881 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_868
  · exact block_869
  · exact block_870
  · exact block_871
  · exact block_872
  · exact block_873
  · exact block_874
  · exact block_875
  · exact block_876
  · exact block_877
  · exact block_878
  · exact block_879
  · exact block_880
  · exact block_881

end BFAsymptotic.ExactNode.CachedNode22
