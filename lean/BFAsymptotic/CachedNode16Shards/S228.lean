import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2052 : block 2052 = true := by decide +kernel
private theorem block_2053 : block 2053 = true := by decide +kernel
private theorem block_2054 : block 2054 = true := by decide +kernel
private theorem block_2055 : block 2055 = true := by decide +kernel
private theorem block_2056 : block 2056 = true := by decide +kernel
private theorem block_2057 : block 2057 = true := by decide +kernel
private theorem block_2058 : block 2058 = true := by decide +kernel
private theorem block_2059 : block 2059 = true := by decide +kernel
private theorem block_2060 : block 2060 = true := by decide +kernel

theorem checked_S228 (b : ℕ) (hl : 2052 ≤ b) (hh : b < 2061) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2052 ∨ b = 2053 ∨ b = 2054 ∨ b = 2055 ∨ b = 2056 ∨ b = 2057 ∨ b = 2058 ∨ b = 2059 ∨ b = 2060 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2052
  · exact block_2053
  · exact block_2054
  · exact block_2055
  · exact block_2056
  · exact block_2057
  · exact block_2058
  · exact block_2059
  · exact block_2060

end BFAsymptotic.ExactNode.CachedNode16
