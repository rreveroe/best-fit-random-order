import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10962 : block 10962 = true := by decide +kernel
private theorem block_10963 : block 10963 = true := by decide +kernel
private theorem block_10964 : block 10964 = true := by decide +kernel
private theorem block_10965 : block 10965 = true := by decide +kernel
private theorem block_10966 : block 10966 = true := by decide +kernel
private theorem block_10967 : block 10967 = true := by decide +kernel
private theorem block_10968 : block 10968 = true := by decide +kernel
private theorem block_10969 : block 10969 = true := by decide +kernel
private theorem block_10970 : block 10970 = true := by decide +kernel
private theorem block_10971 : block 10971 = true := by decide +kernel
private theorem block_10972 : block 10972 = true := by decide +kernel
private theorem block_10973 : block 10973 = true := by decide +kernel
private theorem block_10974 : block 10974 = true := by decide +kernel
private theorem block_10975 : block 10975 = true := by decide +kernel

theorem checked_S783 (b : ℕ) (hl : 10962 ≤ b) (hh : b < 10976) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10962 ∨ b = 10963 ∨ b = 10964 ∨ b = 10965 ∨ b = 10966 ∨ b = 10967 ∨ b = 10968 ∨ b = 10969 ∨ b = 10970 ∨ b = 10971 ∨ b = 10972 ∨ b = 10973 ∨ b = 10974 ∨ b = 10975 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10962
  · exact block_10963
  · exact block_10964
  · exact block_10965
  · exact block_10966
  · exact block_10967
  · exact block_10968
  · exact block_10969
  · exact block_10970
  · exact block_10971
  · exact block_10972
  · exact block_10973
  · exact block_10974
  · exact block_10975

end BFAsymptotic.ExactNode.CachedNode22
