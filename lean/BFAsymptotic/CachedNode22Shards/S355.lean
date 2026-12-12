import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4970 : block 4970 = true := by decide +kernel
private theorem block_4971 : block 4971 = true := by decide +kernel
private theorem block_4972 : block 4972 = true := by decide +kernel
private theorem block_4973 : block 4973 = true := by decide +kernel
private theorem block_4974 : block 4974 = true := by decide +kernel
private theorem block_4975 : block 4975 = true := by decide +kernel
private theorem block_4976 : block 4976 = true := by decide +kernel
private theorem block_4977 : block 4977 = true := by decide +kernel
private theorem block_4978 : block 4978 = true := by decide +kernel
private theorem block_4979 : block 4979 = true := by decide +kernel
private theorem block_4980 : block 4980 = true := by decide +kernel
private theorem block_4981 : block 4981 = true := by decide +kernel
private theorem block_4982 : block 4982 = true := by decide +kernel
private theorem block_4983 : block 4983 = true := by decide +kernel

theorem checked_S355 (b : ℕ) (hl : 4970 ≤ b) (hh : b < 4984) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4970 ∨ b = 4971 ∨ b = 4972 ∨ b = 4973 ∨ b = 4974 ∨ b = 4975 ∨ b = 4976 ∨ b = 4977 ∨ b = 4978 ∨ b = 4979 ∨ b = 4980 ∨ b = 4981 ∨ b = 4982 ∨ b = 4983 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4970
  · exact block_4971
  · exact block_4972
  · exact block_4973
  · exact block_4974
  · exact block_4975
  · exact block_4976
  · exact block_4977
  · exact block_4978
  · exact block_4979
  · exact block_4980
  · exact block_4981
  · exact block_4982
  · exact block_4983

end BFAsymptotic.ExactNode.CachedNode22
