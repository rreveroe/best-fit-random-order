import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9940 : block 9940 = true := by decide +kernel
private theorem block_9941 : block 9941 = true := by decide +kernel
private theorem block_9942 : block 9942 = true := by decide +kernel
private theorem block_9943 : block 9943 = true := by decide +kernel
private theorem block_9944 : block 9944 = true := by decide +kernel
private theorem block_9945 : block 9945 = true := by decide +kernel
private theorem block_9946 : block 9946 = true := by decide +kernel
private theorem block_9947 : block 9947 = true := by decide +kernel
private theorem block_9948 : block 9948 = true := by decide +kernel
private theorem block_9949 : block 9949 = true := by decide +kernel
private theorem block_9950 : block 9950 = true := by decide +kernel
private theorem block_9951 : block 9951 = true := by decide +kernel
private theorem block_9952 : block 9952 = true := by decide +kernel
private theorem block_9953 : block 9953 = true := by decide +kernel

theorem checked_S710 (b : ℕ) (hl : 9940 ≤ b) (hh : b < 9954) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9940 ∨ b = 9941 ∨ b = 9942 ∨ b = 9943 ∨ b = 9944 ∨ b = 9945 ∨ b = 9946 ∨ b = 9947 ∨ b = 9948 ∨ b = 9949 ∨ b = 9950 ∨ b = 9951 ∨ b = 9952 ∨ b = 9953 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9940
  · exact block_9941
  · exact block_9942
  · exact block_9943
  · exact block_9944
  · exact block_9945
  · exact block_9946
  · exact block_9947
  · exact block_9948
  · exact block_9949
  · exact block_9950
  · exact block_9951
  · exact block_9952
  · exact block_9953

end BFAsymptotic.ExactNode.CachedNode22
