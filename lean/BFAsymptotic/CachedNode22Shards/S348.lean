import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4872 : block 4872 = true := by decide +kernel
private theorem block_4873 : block 4873 = true := by decide +kernel
private theorem block_4874 : block 4874 = true := by decide +kernel
private theorem block_4875 : block 4875 = true := by decide +kernel
private theorem block_4876 : block 4876 = true := by decide +kernel
private theorem block_4877 : block 4877 = true := by decide +kernel
private theorem block_4878 : block 4878 = true := by decide +kernel
private theorem block_4879 : block 4879 = true := by decide +kernel
private theorem block_4880 : block 4880 = true := by decide +kernel
private theorem block_4881 : block 4881 = true := by decide +kernel
private theorem block_4882 : block 4882 = true := by decide +kernel
private theorem block_4883 : block 4883 = true := by decide +kernel
private theorem block_4884 : block 4884 = true := by decide +kernel
private theorem block_4885 : block 4885 = true := by decide +kernel

theorem checked_S348 (b : ℕ) (hl : 4872 ≤ b) (hh : b < 4886) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4872 ∨ b = 4873 ∨ b = 4874 ∨ b = 4875 ∨ b = 4876 ∨ b = 4877 ∨ b = 4878 ∨ b = 4879 ∨ b = 4880 ∨ b = 4881 ∨ b = 4882 ∨ b = 4883 ∨ b = 4884 ∨ b = 4885 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4872
  · exact block_4873
  · exact block_4874
  · exact block_4875
  · exact block_4876
  · exact block_4877
  · exact block_4878
  · exact block_4879
  · exact block_4880
  · exact block_4881
  · exact block_4882
  · exact block_4883
  · exact block_4884
  · exact block_4885

end BFAsymptotic.ExactNode.CachedNode22
