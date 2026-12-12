import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9884 : block 9884 = true := by decide +kernel
private theorem block_9885 : block 9885 = true := by decide +kernel
private theorem block_9886 : block 9886 = true := by decide +kernel
private theorem block_9887 : block 9887 = true := by decide +kernel
private theorem block_9888 : block 9888 = true := by decide +kernel
private theorem block_9889 : block 9889 = true := by decide +kernel
private theorem block_9890 : block 9890 = true := by decide +kernel
private theorem block_9891 : block 9891 = true := by decide +kernel
private theorem block_9892 : block 9892 = true := by decide +kernel
private theorem block_9893 : block 9893 = true := by decide +kernel
private theorem block_9894 : block 9894 = true := by decide +kernel
private theorem block_9895 : block 9895 = true := by decide +kernel
private theorem block_9896 : block 9896 = true := by decide +kernel
private theorem block_9897 : block 9897 = true := by decide +kernel

theorem checked_S706 (b : ℕ) (hl : 9884 ≤ b) (hh : b < 9898) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9884 ∨ b = 9885 ∨ b = 9886 ∨ b = 9887 ∨ b = 9888 ∨ b = 9889 ∨ b = 9890 ∨ b = 9891 ∨ b = 9892 ∨ b = 9893 ∨ b = 9894 ∨ b = 9895 ∨ b = 9896 ∨ b = 9897 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9884
  · exact block_9885
  · exact block_9886
  · exact block_9887
  · exact block_9888
  · exact block_9889
  · exact block_9890
  · exact block_9891
  · exact block_9892
  · exact block_9893
  · exact block_9894
  · exact block_9895
  · exact block_9896
  · exact block_9897

end BFAsymptotic.ExactNode.CachedNode22
