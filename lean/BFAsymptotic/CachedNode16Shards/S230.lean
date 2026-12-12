import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2070 : block 2070 = true := by decide +kernel
private theorem block_2071 : block 2071 = true := by decide +kernel
private theorem block_2072 : block 2072 = true := by decide +kernel
private theorem block_2073 : block 2073 = true := by decide +kernel
private theorem block_2074 : block 2074 = true := by decide +kernel
private theorem block_2075 : block 2075 = true := by decide +kernel
private theorem block_2076 : block 2076 = true := by decide +kernel
private theorem block_2077 : block 2077 = true := by decide +kernel
private theorem block_2078 : block 2078 = true := by decide +kernel

theorem checked_S230 (b : ℕ) (hl : 2070 ≤ b) (hh : b < 2079) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2070 ∨ b = 2071 ∨ b = 2072 ∨ b = 2073 ∨ b = 2074 ∨ b = 2075 ∨ b = 2076 ∨ b = 2077 ∨ b = 2078 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2070
  · exact block_2071
  · exact block_2072
  · exact block_2073
  · exact block_2074
  · exact block_2075
  · exact block_2076
  · exact block_2077
  · exact block_2078

end BFAsymptotic.ExactNode.CachedNode16
