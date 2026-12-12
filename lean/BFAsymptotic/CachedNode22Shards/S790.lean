import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11060 : block 11060 = true := by decide +kernel
private theorem block_11061 : block 11061 = true := by decide +kernel
private theorem block_11062 : block 11062 = true := by decide +kernel
private theorem block_11063 : block 11063 = true := by decide +kernel
private theorem block_11064 : block 11064 = true := by decide +kernel
private theorem block_11065 : block 11065 = true := by decide +kernel
private theorem block_11066 : block 11066 = true := by decide +kernel
private theorem block_11067 : block 11067 = true := by decide +kernel
private theorem block_11068 : block 11068 = true := by decide +kernel
private theorem block_11069 : block 11069 = true := by decide +kernel
private theorem block_11070 : block 11070 = true := by decide +kernel
private theorem block_11071 : block 11071 = true := by decide +kernel
private theorem block_11072 : block 11072 = true := by decide +kernel
private theorem block_11073 : block 11073 = true := by decide +kernel

theorem checked_S790 (b : ℕ) (hl : 11060 ≤ b) (hh : b < 11074) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11060 ∨ b = 11061 ∨ b = 11062 ∨ b = 11063 ∨ b = 11064 ∨ b = 11065 ∨ b = 11066 ∨ b = 11067 ∨ b = 11068 ∨ b = 11069 ∨ b = 11070 ∨ b = 11071 ∨ b = 11072 ∨ b = 11073 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11060
  · exact block_11061
  · exact block_11062
  · exact block_11063
  · exact block_11064
  · exact block_11065
  · exact block_11066
  · exact block_11067
  · exact block_11068
  · exact block_11069
  · exact block_11070
  · exact block_11071
  · exact block_11072
  · exact block_11073

end BFAsymptotic.ExactNode.CachedNode22
