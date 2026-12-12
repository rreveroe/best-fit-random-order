import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9968 : block 9968 = true := by decide +kernel
private theorem block_9969 : block 9969 = true := by decide +kernel
private theorem block_9970 : block 9970 = true := by decide +kernel
private theorem block_9971 : block 9971 = true := by decide +kernel
private theorem block_9972 : block 9972 = true := by decide +kernel
private theorem block_9973 : block 9973 = true := by decide +kernel
private theorem block_9974 : block 9974 = true := by decide +kernel
private theorem block_9975 : block 9975 = true := by decide +kernel
private theorem block_9976 : block 9976 = true := by decide +kernel
private theorem block_9977 : block 9977 = true := by decide +kernel
private theorem block_9978 : block 9978 = true := by decide +kernel
private theorem block_9979 : block 9979 = true := by decide +kernel
private theorem block_9980 : block 9980 = true := by decide +kernel
private theorem block_9981 : block 9981 = true := by decide +kernel

theorem checked_S712 (b : ℕ) (hl : 9968 ≤ b) (hh : b < 9982) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9968 ∨ b = 9969 ∨ b = 9970 ∨ b = 9971 ∨ b = 9972 ∨ b = 9973 ∨ b = 9974 ∨ b = 9975 ∨ b = 9976 ∨ b = 9977 ∨ b = 9978 ∨ b = 9979 ∨ b = 9980 ∨ b = 9981 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9968
  · exact block_9969
  · exact block_9970
  · exact block_9971
  · exact block_9972
  · exact block_9973
  · exact block_9974
  · exact block_9975
  · exact block_9976
  · exact block_9977
  · exact block_9978
  · exact block_9979
  · exact block_9980
  · exact block_9981

end BFAsymptotic.ExactNode.CachedNode22
