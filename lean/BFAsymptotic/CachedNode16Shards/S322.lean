import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2898 : block 2898 = true := by decide +kernel
private theorem block_2899 : block 2899 = true := by decide +kernel
private theorem block_2900 : block 2900 = true := by decide +kernel
private theorem block_2901 : block 2901 = true := by decide +kernel
private theorem block_2902 : block 2902 = true := by decide +kernel
private theorem block_2903 : block 2903 = true := by decide +kernel
private theorem block_2904 : block 2904 = true := by decide +kernel
private theorem block_2905 : block 2905 = true := by decide +kernel
private theorem block_2906 : block 2906 = true := by decide +kernel

theorem checked_S322 (b : ℕ) (hl : 2898 ≤ b) (hh : b < 2907) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2898 ∨ b = 2899 ∨ b = 2900 ∨ b = 2901 ∨ b = 2902 ∨ b = 2903 ∨ b = 2904 ∨ b = 2905 ∨ b = 2906 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2898
  · exact block_2899
  · exact block_2900
  · exact block_2901
  · exact block_2902
  · exact block_2903
  · exact block_2904
  · exact block_2905
  · exact block_2906

end BFAsymptotic.ExactNode.CachedNode16
