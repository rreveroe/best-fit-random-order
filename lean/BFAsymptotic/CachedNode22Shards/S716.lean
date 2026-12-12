import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10024 : block 10024 = true := by decide +kernel
private theorem block_10025 : block 10025 = true := by decide +kernel
private theorem block_10026 : block 10026 = true := by decide +kernel
private theorem block_10027 : block 10027 = true := by decide +kernel
private theorem block_10028 : block 10028 = true := by decide +kernel
private theorem block_10029 : block 10029 = true := by decide +kernel
private theorem block_10030 : block 10030 = true := by decide +kernel
private theorem block_10031 : block 10031 = true := by decide +kernel
private theorem block_10032 : block 10032 = true := by decide +kernel
private theorem block_10033 : block 10033 = true := by decide +kernel
private theorem block_10034 : block 10034 = true := by decide +kernel
private theorem block_10035 : block 10035 = true := by decide +kernel
private theorem block_10036 : block 10036 = true := by decide +kernel
private theorem block_10037 : block 10037 = true := by decide +kernel

theorem checked_S716 (b : ℕ) (hl : 10024 ≤ b) (hh : b < 10038) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10024 ∨ b = 10025 ∨ b = 10026 ∨ b = 10027 ∨ b = 10028 ∨ b = 10029 ∨ b = 10030 ∨ b = 10031 ∨ b = 10032 ∨ b = 10033 ∨ b = 10034 ∨ b = 10035 ∨ b = 10036 ∨ b = 10037 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10024
  · exact block_10025
  · exact block_10026
  · exact block_10027
  · exact block_10028
  · exact block_10029
  · exact block_10030
  · exact block_10031
  · exact block_10032
  · exact block_10033
  · exact block_10034
  · exact block_10035
  · exact block_10036
  · exact block_10037

end BFAsymptotic.ExactNode.CachedNode22
