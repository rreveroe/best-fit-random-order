import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5964 : block 5964 = true := by decide +kernel
private theorem block_5965 : block 5965 = true := by decide +kernel
private theorem block_5966 : block 5966 = true := by decide +kernel
private theorem block_5967 : block 5967 = true := by decide +kernel
private theorem block_5968 : block 5968 = true := by decide +kernel
private theorem block_5969 : block 5969 = true := by decide +kernel
private theorem block_5970 : block 5970 = true := by decide +kernel
private theorem block_5971 : block 5971 = true := by decide +kernel
private theorem block_5972 : block 5972 = true := by decide +kernel
private theorem block_5973 : block 5973 = true := by decide +kernel
private theorem block_5974 : block 5974 = true := by decide +kernel
private theorem block_5975 : block 5975 = true := by decide +kernel
private theorem block_5976 : block 5976 = true := by decide +kernel
private theorem block_5977 : block 5977 = true := by decide +kernel

theorem checked_S426 (b : ℕ) (hl : 5964 ≤ b) (hh : b < 5978) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5964 ∨ b = 5965 ∨ b = 5966 ∨ b = 5967 ∨ b = 5968 ∨ b = 5969 ∨ b = 5970 ∨ b = 5971 ∨ b = 5972 ∨ b = 5973 ∨ b = 5974 ∨ b = 5975 ∨ b = 5976 ∨ b = 5977 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5964
  · exact block_5965
  · exact block_5966
  · exact block_5967
  · exact block_5968
  · exact block_5969
  · exact block_5970
  · exact block_5971
  · exact block_5972
  · exact block_5973
  · exact block_5974
  · exact block_5975
  · exact block_5976
  · exact block_5977

end BFAsymptotic.ExactNode.CachedNode22
