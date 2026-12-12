import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10864 : block 10864 = true := by decide +kernel
private theorem block_10865 : block 10865 = true := by decide +kernel
private theorem block_10866 : block 10866 = true := by decide +kernel
private theorem block_10867 : block 10867 = true := by decide +kernel
private theorem block_10868 : block 10868 = true := by decide +kernel
private theorem block_10869 : block 10869 = true := by decide +kernel
private theorem block_10870 : block 10870 = true := by decide +kernel
private theorem block_10871 : block 10871 = true := by decide +kernel
private theorem block_10872 : block 10872 = true := by decide +kernel
private theorem block_10873 : block 10873 = true := by decide +kernel
private theorem block_10874 : block 10874 = true := by decide +kernel
private theorem block_10875 : block 10875 = true := by decide +kernel
private theorem block_10876 : block 10876 = true := by decide +kernel
private theorem block_10877 : block 10877 = true := by decide +kernel

theorem checked_S776 (b : ℕ) (hl : 10864 ≤ b) (hh : b < 10878) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10864 ∨ b = 10865 ∨ b = 10866 ∨ b = 10867 ∨ b = 10868 ∨ b = 10869 ∨ b = 10870 ∨ b = 10871 ∨ b = 10872 ∨ b = 10873 ∨ b = 10874 ∨ b = 10875 ∨ b = 10876 ∨ b = 10877 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10864
  · exact block_10865
  · exact block_10866
  · exact block_10867
  · exact block_10868
  · exact block_10869
  · exact block_10870
  · exact block_10871
  · exact block_10872
  · exact block_10873
  · exact block_10874
  · exact block_10875
  · exact block_10876
  · exact block_10877

end BFAsymptotic.ExactNode.CachedNode22
