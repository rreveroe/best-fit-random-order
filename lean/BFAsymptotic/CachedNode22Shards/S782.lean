import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10948 : block 10948 = true := by decide +kernel
private theorem block_10949 : block 10949 = true := by decide +kernel
private theorem block_10950 : block 10950 = true := by decide +kernel
private theorem block_10951 : block 10951 = true := by decide +kernel
private theorem block_10952 : block 10952 = true := by decide +kernel
private theorem block_10953 : block 10953 = true := by decide +kernel
private theorem block_10954 : block 10954 = true := by decide +kernel
private theorem block_10955 : block 10955 = true := by decide +kernel
private theorem block_10956 : block 10956 = true := by decide +kernel
private theorem block_10957 : block 10957 = true := by decide +kernel
private theorem block_10958 : block 10958 = true := by decide +kernel
private theorem block_10959 : block 10959 = true := by decide +kernel
private theorem block_10960 : block 10960 = true := by decide +kernel
private theorem block_10961 : block 10961 = true := by decide +kernel

theorem checked_S782 (b : ℕ) (hl : 10948 ≤ b) (hh : b < 10962) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10948 ∨ b = 10949 ∨ b = 10950 ∨ b = 10951 ∨ b = 10952 ∨ b = 10953 ∨ b = 10954 ∨ b = 10955 ∨ b = 10956 ∨ b = 10957 ∨ b = 10958 ∨ b = 10959 ∨ b = 10960 ∨ b = 10961 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10948
  · exact block_10949
  · exact block_10950
  · exact block_10951
  · exact block_10952
  · exact block_10953
  · exact block_10954
  · exact block_10955
  · exact block_10956
  · exact block_10957
  · exact block_10958
  · exact block_10959
  · exact block_10960
  · exact block_10961

end BFAsymptotic.ExactNode.CachedNode22
