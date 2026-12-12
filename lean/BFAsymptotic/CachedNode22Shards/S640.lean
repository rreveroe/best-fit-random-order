import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8960 : block 8960 = true := by decide +kernel
private theorem block_8961 : block 8961 = true := by decide +kernel
private theorem block_8962 : block 8962 = true := by decide +kernel
private theorem block_8963 : block 8963 = true := by decide +kernel
private theorem block_8964 : block 8964 = true := by decide +kernel
private theorem block_8965 : block 8965 = true := by decide +kernel
private theorem block_8966 : block 8966 = true := by decide +kernel
private theorem block_8967 : block 8967 = true := by decide +kernel
private theorem block_8968 : block 8968 = true := by decide +kernel
private theorem block_8969 : block 8969 = true := by decide +kernel
private theorem block_8970 : block 8970 = true := by decide +kernel
private theorem block_8971 : block 8971 = true := by decide +kernel
private theorem block_8972 : block 8972 = true := by decide +kernel
private theorem block_8973 : block 8973 = true := by decide +kernel

theorem checked_S640 (b : ℕ) (hl : 8960 ≤ b) (hh : b < 8974) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8960 ∨ b = 8961 ∨ b = 8962 ∨ b = 8963 ∨ b = 8964 ∨ b = 8965 ∨ b = 8966 ∨ b = 8967 ∨ b = 8968 ∨ b = 8969 ∨ b = 8970 ∨ b = 8971 ∨ b = 8972 ∨ b = 8973 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8960
  · exact block_8961
  · exact block_8962
  · exact block_8963
  · exact block_8964
  · exact block_8965
  · exact block_8966
  · exact block_8967
  · exact block_8968
  · exact block_8969
  · exact block_8970
  · exact block_8971
  · exact block_8972
  · exact block_8973

end BFAsymptotic.ExactNode.CachedNode22
