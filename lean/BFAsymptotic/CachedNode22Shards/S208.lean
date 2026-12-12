import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2912 : block 2912 = true := by decide +kernel
private theorem block_2913 : block 2913 = true := by decide +kernel
private theorem block_2914 : block 2914 = true := by decide +kernel
private theorem block_2915 : block 2915 = true := by decide +kernel
private theorem block_2916 : block 2916 = true := by decide +kernel
private theorem block_2917 : block 2917 = true := by decide +kernel
private theorem block_2918 : block 2918 = true := by decide +kernel
private theorem block_2919 : block 2919 = true := by decide +kernel
private theorem block_2920 : block 2920 = true := by decide +kernel
private theorem block_2921 : block 2921 = true := by decide +kernel
private theorem block_2922 : block 2922 = true := by decide +kernel
private theorem block_2923 : block 2923 = true := by decide +kernel
private theorem block_2924 : block 2924 = true := by decide +kernel
private theorem block_2925 : block 2925 = true := by decide +kernel

theorem checked_S208 (b : ℕ) (hl : 2912 ≤ b) (hh : b < 2926) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2912 ∨ b = 2913 ∨ b = 2914 ∨ b = 2915 ∨ b = 2916 ∨ b = 2917 ∨ b = 2918 ∨ b = 2919 ∨ b = 2920 ∨ b = 2921 ∨ b = 2922 ∨ b = 2923 ∨ b = 2924 ∨ b = 2925 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2912
  · exact block_2913
  · exact block_2914
  · exact block_2915
  · exact block_2916
  · exact block_2917
  · exact block_2918
  · exact block_2919
  · exact block_2920
  · exact block_2921
  · exact block_2922
  · exact block_2923
  · exact block_2924
  · exact block_2925

end BFAsymptotic.ExactNode.CachedNode22
