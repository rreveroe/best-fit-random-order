import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7028 : block 7028 = true := by decide +kernel
private theorem block_7029 : block 7029 = true := by decide +kernel
private theorem block_7030 : block 7030 = true := by decide +kernel
private theorem block_7031 : block 7031 = true := by decide +kernel
private theorem block_7032 : block 7032 = true := by decide +kernel
private theorem block_7033 : block 7033 = true := by decide +kernel
private theorem block_7034 : block 7034 = true := by decide +kernel
private theorem block_7035 : block 7035 = true := by decide +kernel
private theorem block_7036 : block 7036 = true := by decide +kernel
private theorem block_7037 : block 7037 = true := by decide +kernel
private theorem block_7038 : block 7038 = true := by decide +kernel
private theorem block_7039 : block 7039 = true := by decide +kernel
private theorem block_7040 : block 7040 = true := by decide +kernel
private theorem block_7041 : block 7041 = true := by decide +kernel

theorem checked_S502 (b : ℕ) (hl : 7028 ≤ b) (hh : b < 7042) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7028 ∨ b = 7029 ∨ b = 7030 ∨ b = 7031 ∨ b = 7032 ∨ b = 7033 ∨ b = 7034 ∨ b = 7035 ∨ b = 7036 ∨ b = 7037 ∨ b = 7038 ∨ b = 7039 ∨ b = 7040 ∨ b = 7041 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7028
  · exact block_7029
  · exact block_7030
  · exact block_7031
  · exact block_7032
  · exact block_7033
  · exact block_7034
  · exact block_7035
  · exact block_7036
  · exact block_7037
  · exact block_7038
  · exact block_7039
  · exact block_7040
  · exact block_7041

end BFAsymptotic.ExactNode.CachedNode22
