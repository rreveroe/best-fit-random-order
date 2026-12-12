import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7966 : block 7966 = true := by decide +kernel
private theorem block_7967 : block 7967 = true := by decide +kernel
private theorem block_7968 : block 7968 = true := by decide +kernel
private theorem block_7969 : block 7969 = true := by decide +kernel
private theorem block_7970 : block 7970 = true := by decide +kernel
private theorem block_7971 : block 7971 = true := by decide +kernel
private theorem block_7972 : block 7972 = true := by decide +kernel
private theorem block_7973 : block 7973 = true := by decide +kernel
private theorem block_7974 : block 7974 = true := by decide +kernel
private theorem block_7975 : block 7975 = true := by decide +kernel
private theorem block_7976 : block 7976 = true := by decide +kernel
private theorem block_7977 : block 7977 = true := by decide +kernel
private theorem block_7978 : block 7978 = true := by decide +kernel
private theorem block_7979 : block 7979 = true := by decide +kernel

theorem checked_S569 (b : ℕ) (hl : 7966 ≤ b) (hh : b < 7980) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7966 ∨ b = 7967 ∨ b = 7968 ∨ b = 7969 ∨ b = 7970 ∨ b = 7971 ∨ b = 7972 ∨ b = 7973 ∨ b = 7974 ∨ b = 7975 ∨ b = 7976 ∨ b = 7977 ∨ b = 7978 ∨ b = 7979 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7966
  · exact block_7967
  · exact block_7968
  · exact block_7969
  · exact block_7970
  · exact block_7971
  · exact block_7972
  · exact block_7973
  · exact block_7974
  · exact block_7975
  · exact block_7976
  · exact block_7977
  · exact block_7978
  · exact block_7979

end BFAsymptotic.ExactNode.CachedNode22
