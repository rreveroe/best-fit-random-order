import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7882 : block 7882 = true := by decide +kernel
private theorem block_7883 : block 7883 = true := by decide +kernel
private theorem block_7884 : block 7884 = true := by decide +kernel
private theorem block_7885 : block 7885 = true := by decide +kernel
private theorem block_7886 : block 7886 = true := by decide +kernel
private theorem block_7887 : block 7887 = true := by decide +kernel
private theorem block_7888 : block 7888 = true := by decide +kernel
private theorem block_7889 : block 7889 = true := by decide +kernel
private theorem block_7890 : block 7890 = true := by decide +kernel
private theorem block_7891 : block 7891 = true := by decide +kernel
private theorem block_7892 : block 7892 = true := by decide +kernel
private theorem block_7893 : block 7893 = true := by decide +kernel
private theorem block_7894 : block 7894 = true := by decide +kernel
private theorem block_7895 : block 7895 = true := by decide +kernel

theorem checked_S563 (b : ℕ) (hl : 7882 ≤ b) (hh : b < 7896) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7882 ∨ b = 7883 ∨ b = 7884 ∨ b = 7885 ∨ b = 7886 ∨ b = 7887 ∨ b = 7888 ∨ b = 7889 ∨ b = 7890 ∨ b = 7891 ∨ b = 7892 ∨ b = 7893 ∨ b = 7894 ∨ b = 7895 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7882
  · exact block_7883
  · exact block_7884
  · exact block_7885
  · exact block_7886
  · exact block_7887
  · exact block_7888
  · exact block_7889
  · exact block_7890
  · exact block_7891
  · exact block_7892
  · exact block_7893
  · exact block_7894
  · exact block_7895

end BFAsymptotic.ExactNode.CachedNode22
