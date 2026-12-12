import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5068 : block 5068 = true := by decide +kernel
private theorem block_5069 : block 5069 = true := by decide +kernel
private theorem block_5070 : block 5070 = true := by decide +kernel
private theorem block_5071 : block 5071 = true := by decide +kernel
private theorem block_5072 : block 5072 = true := by decide +kernel
private theorem block_5073 : block 5073 = true := by decide +kernel
private theorem block_5074 : block 5074 = true := by decide +kernel
private theorem block_5075 : block 5075 = true := by decide +kernel
private theorem block_5076 : block 5076 = true := by decide +kernel
private theorem block_5077 : block 5077 = true := by decide +kernel
private theorem block_5078 : block 5078 = true := by decide +kernel
private theorem block_5079 : block 5079 = true := by decide +kernel
private theorem block_5080 : block 5080 = true := by decide +kernel
private theorem block_5081 : block 5081 = true := by decide +kernel

theorem checked_S362 (b : ℕ) (hl : 5068 ≤ b) (hh : b < 5082) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5068 ∨ b = 5069 ∨ b = 5070 ∨ b = 5071 ∨ b = 5072 ∨ b = 5073 ∨ b = 5074 ∨ b = 5075 ∨ b = 5076 ∨ b = 5077 ∨ b = 5078 ∨ b = 5079 ∨ b = 5080 ∨ b = 5081 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5068
  · exact block_5069
  · exact block_5070
  · exact block_5071
  · exact block_5072
  · exact block_5073
  · exact block_5074
  · exact block_5075
  · exact block_5076
  · exact block_5077
  · exact block_5078
  · exact block_5079
  · exact block_5080
  · exact block_5081

end BFAsymptotic.ExactNode.CachedNode22
