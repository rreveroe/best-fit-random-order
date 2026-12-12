import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8974 : block 8974 = true := by decide +kernel
private theorem block_8975 : block 8975 = true := by decide +kernel
private theorem block_8976 : block 8976 = true := by decide +kernel
private theorem block_8977 : block 8977 = true := by decide +kernel
private theorem block_8978 : block 8978 = true := by decide +kernel
private theorem block_8979 : block 8979 = true := by decide +kernel
private theorem block_8980 : block 8980 = true := by decide +kernel
private theorem block_8981 : block 8981 = true := by decide +kernel
private theorem block_8982 : block 8982 = true := by decide +kernel
private theorem block_8983 : block 8983 = true := by decide +kernel
private theorem block_8984 : block 8984 = true := by decide +kernel
private theorem block_8985 : block 8985 = true := by decide +kernel
private theorem block_8986 : block 8986 = true := by decide +kernel
private theorem block_8987 : block 8987 = true := by decide +kernel

theorem checked_S641 (b : ℕ) (hl : 8974 ≤ b) (hh : b < 8988) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8974 ∨ b = 8975 ∨ b = 8976 ∨ b = 8977 ∨ b = 8978 ∨ b = 8979 ∨ b = 8980 ∨ b = 8981 ∨ b = 8982 ∨ b = 8983 ∨ b = 8984 ∨ b = 8985 ∨ b = 8986 ∨ b = 8987 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8974
  · exact block_8975
  · exact block_8976
  · exact block_8977
  · exact block_8978
  · exact block_8979
  · exact block_8980
  · exact block_8981
  · exact block_8982
  · exact block_8983
  · exact block_8984
  · exact block_8985
  · exact block_8986
  · exact block_8987

end BFAsymptotic.ExactNode.CachedNode22
