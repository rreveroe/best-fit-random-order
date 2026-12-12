import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6888 : block 6888 = true := by decide +kernel
private theorem block_6889 : block 6889 = true := by decide +kernel
private theorem block_6890 : block 6890 = true := by decide +kernel
private theorem block_6891 : block 6891 = true := by decide +kernel
private theorem block_6892 : block 6892 = true := by decide +kernel
private theorem block_6893 : block 6893 = true := by decide +kernel
private theorem block_6894 : block 6894 = true := by decide +kernel
private theorem block_6895 : block 6895 = true := by decide +kernel
private theorem block_6896 : block 6896 = true := by decide +kernel
private theorem block_6897 : block 6897 = true := by decide +kernel
private theorem block_6898 : block 6898 = true := by decide +kernel
private theorem block_6899 : block 6899 = true := by decide +kernel
private theorem block_6900 : block 6900 = true := by decide +kernel
private theorem block_6901 : block 6901 = true := by decide +kernel

theorem checked_S492 (b : ℕ) (hl : 6888 ≤ b) (hh : b < 6902) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6888 ∨ b = 6889 ∨ b = 6890 ∨ b = 6891 ∨ b = 6892 ∨ b = 6893 ∨ b = 6894 ∨ b = 6895 ∨ b = 6896 ∨ b = 6897 ∨ b = 6898 ∨ b = 6899 ∨ b = 6900 ∨ b = 6901 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6888
  · exact block_6889
  · exact block_6890
  · exact block_6891
  · exact block_6892
  · exact block_6893
  · exact block_6894
  · exact block_6895
  · exact block_6896
  · exact block_6897
  · exact block_6898
  · exact block_6899
  · exact block_6900
  · exact block_6901

end BFAsymptotic.ExactNode.CachedNode22
