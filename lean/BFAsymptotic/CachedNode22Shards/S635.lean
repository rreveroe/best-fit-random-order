import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8890 : block 8890 = true := by decide +kernel
private theorem block_8891 : block 8891 = true := by decide +kernel
private theorem block_8892 : block 8892 = true := by decide +kernel
private theorem block_8893 : block 8893 = true := by decide +kernel
private theorem block_8894 : block 8894 = true := by decide +kernel
private theorem block_8895 : block 8895 = true := by decide +kernel
private theorem block_8896 : block 8896 = true := by decide +kernel
private theorem block_8897 : block 8897 = true := by decide +kernel
private theorem block_8898 : block 8898 = true := by decide +kernel
private theorem block_8899 : block 8899 = true := by decide +kernel
private theorem block_8900 : block 8900 = true := by decide +kernel
private theorem block_8901 : block 8901 = true := by decide +kernel
private theorem block_8902 : block 8902 = true := by decide +kernel
private theorem block_8903 : block 8903 = true := by decide +kernel

theorem checked_S635 (b : ℕ) (hl : 8890 ≤ b) (hh : b < 8904) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8890 ∨ b = 8891 ∨ b = 8892 ∨ b = 8893 ∨ b = 8894 ∨ b = 8895 ∨ b = 8896 ∨ b = 8897 ∨ b = 8898 ∨ b = 8899 ∨ b = 8900 ∨ b = 8901 ∨ b = 8902 ∨ b = 8903 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8890
  · exact block_8891
  · exact block_8892
  · exact block_8893
  · exact block_8894
  · exact block_8895
  · exact block_8896
  · exact block_8897
  · exact block_8898
  · exact block_8899
  · exact block_8900
  · exact block_8901
  · exact block_8902
  · exact block_8903

end BFAsymptotic.ExactNode.CachedNode22
