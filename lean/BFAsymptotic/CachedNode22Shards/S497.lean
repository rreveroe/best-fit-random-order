import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6958 : block 6958 = true := by decide +kernel
private theorem block_6959 : block 6959 = true := by decide +kernel
private theorem block_6960 : block 6960 = true := by decide +kernel
private theorem block_6961 : block 6961 = true := by decide +kernel
private theorem block_6962 : block 6962 = true := by decide +kernel
private theorem block_6963 : block 6963 = true := by decide +kernel
private theorem block_6964 : block 6964 = true := by decide +kernel
private theorem block_6965 : block 6965 = true := by decide +kernel
private theorem block_6966 : block 6966 = true := by decide +kernel
private theorem block_6967 : block 6967 = true := by decide +kernel
private theorem block_6968 : block 6968 = true := by decide +kernel
private theorem block_6969 : block 6969 = true := by decide +kernel
private theorem block_6970 : block 6970 = true := by decide +kernel
private theorem block_6971 : block 6971 = true := by decide +kernel

theorem checked_S497 (b : ℕ) (hl : 6958 ≤ b) (hh : b < 6972) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6958 ∨ b = 6959 ∨ b = 6960 ∨ b = 6961 ∨ b = 6962 ∨ b = 6963 ∨ b = 6964 ∨ b = 6965 ∨ b = 6966 ∨ b = 6967 ∨ b = 6968 ∨ b = 6969 ∨ b = 6970 ∨ b = 6971 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6958
  · exact block_6959
  · exact block_6960
  · exact block_6961
  · exact block_6962
  · exact block_6963
  · exact block_6964
  · exact block_6965
  · exact block_6966
  · exact block_6967
  · exact block_6968
  · exact block_6969
  · exact block_6970
  · exact block_6971

end BFAsymptotic.ExactNode.CachedNode22
