import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7868 : block 7868 = true := by decide +kernel
private theorem block_7869 : block 7869 = true := by decide +kernel
private theorem block_7870 : block 7870 = true := by decide +kernel
private theorem block_7871 : block 7871 = true := by decide +kernel
private theorem block_7872 : block 7872 = true := by decide +kernel
private theorem block_7873 : block 7873 = true := by decide +kernel
private theorem block_7874 : block 7874 = true := by decide +kernel
private theorem block_7875 : block 7875 = true := by decide +kernel
private theorem block_7876 : block 7876 = true := by decide +kernel
private theorem block_7877 : block 7877 = true := by decide +kernel
private theorem block_7878 : block 7878 = true := by decide +kernel
private theorem block_7879 : block 7879 = true := by decide +kernel
private theorem block_7880 : block 7880 = true := by decide +kernel
private theorem block_7881 : block 7881 = true := by decide +kernel

theorem checked_S562 (b : ℕ) (hl : 7868 ≤ b) (hh : b < 7882) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7868 ∨ b = 7869 ∨ b = 7870 ∨ b = 7871 ∨ b = 7872 ∨ b = 7873 ∨ b = 7874 ∨ b = 7875 ∨ b = 7876 ∨ b = 7877 ∨ b = 7878 ∨ b = 7879 ∨ b = 7880 ∨ b = 7881 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7868
  · exact block_7869
  · exact block_7870
  · exact block_7871
  · exact block_7872
  · exact block_7873
  · exact block_7874
  · exact block_7875
  · exact block_7876
  · exact block_7877
  · exact block_7878
  · exact block_7879
  · exact block_7880
  · exact block_7881

end BFAsymptotic.ExactNode.CachedNode22
