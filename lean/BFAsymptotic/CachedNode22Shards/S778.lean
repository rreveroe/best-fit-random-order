import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10892 : block 10892 = true := by decide +kernel
private theorem block_10893 : block 10893 = true := by decide +kernel
private theorem block_10894 : block 10894 = true := by decide +kernel
private theorem block_10895 : block 10895 = true := by decide +kernel
private theorem block_10896 : block 10896 = true := by decide +kernel
private theorem block_10897 : block 10897 = true := by decide +kernel
private theorem block_10898 : block 10898 = true := by decide +kernel
private theorem block_10899 : block 10899 = true := by decide +kernel
private theorem block_10900 : block 10900 = true := by decide +kernel
private theorem block_10901 : block 10901 = true := by decide +kernel
private theorem block_10902 : block 10902 = true := by decide +kernel
private theorem block_10903 : block 10903 = true := by decide +kernel
private theorem block_10904 : block 10904 = true := by decide +kernel
private theorem block_10905 : block 10905 = true := by decide +kernel

theorem checked_S778 (b : ℕ) (hl : 10892 ≤ b) (hh : b < 10906) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10892 ∨ b = 10893 ∨ b = 10894 ∨ b = 10895 ∨ b = 10896 ∨ b = 10897 ∨ b = 10898 ∨ b = 10899 ∨ b = 10900 ∨ b = 10901 ∨ b = 10902 ∨ b = 10903 ∨ b = 10904 ∨ b = 10905 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10892
  · exact block_10893
  · exact block_10894
  · exact block_10895
  · exact block_10896
  · exact block_10897
  · exact block_10898
  · exact block_10899
  · exact block_10900
  · exact block_10901
  · exact block_10902
  · exact block_10903
  · exact block_10904
  · exact block_10905

end BFAsymptotic.ExactNode.CachedNode22
