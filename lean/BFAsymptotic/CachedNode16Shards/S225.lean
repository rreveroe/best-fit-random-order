import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2025 : block 2025 = true := by decide +kernel
private theorem block_2026 : block 2026 = true := by decide +kernel
private theorem block_2027 : block 2027 = true := by decide +kernel
private theorem block_2028 : block 2028 = true := by decide +kernel
private theorem block_2029 : block 2029 = true := by decide +kernel
private theorem block_2030 : block 2030 = true := by decide +kernel
private theorem block_2031 : block 2031 = true := by decide +kernel
private theorem block_2032 : block 2032 = true := by decide +kernel
private theorem block_2033 : block 2033 = true := by decide +kernel

theorem checked_S225 (b : ℕ) (hl : 2025 ≤ b) (hh : b < 2034) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2025 ∨ b = 2026 ∨ b = 2027 ∨ b = 2028 ∨ b = 2029 ∨ b = 2030 ∨ b = 2031 ∨ b = 2032 ∨ b = 2033 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2025
  · exact block_2026
  · exact block_2027
  · exact block_2028
  · exact block_2029
  · exact block_2030
  · exact block_2031
  · exact block_2032
  · exact block_2033

end BFAsymptotic.ExactNode.CachedNode16
