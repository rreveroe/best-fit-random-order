import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6062 : block 6062 = true := by decide +kernel
private theorem block_6063 : block 6063 = true := by decide +kernel
private theorem block_6064 : block 6064 = true := by decide +kernel
private theorem block_6065 : block 6065 = true := by decide +kernel
private theorem block_6066 : block 6066 = true := by decide +kernel
private theorem block_6067 : block 6067 = true := by decide +kernel
private theorem block_6068 : block 6068 = true := by decide +kernel
private theorem block_6069 : block 6069 = true := by decide +kernel
private theorem block_6070 : block 6070 = true := by decide +kernel
private theorem block_6071 : block 6071 = true := by decide +kernel
private theorem block_6072 : block 6072 = true := by decide +kernel
private theorem block_6073 : block 6073 = true := by decide +kernel
private theorem block_6074 : block 6074 = true := by decide +kernel
private theorem block_6075 : block 6075 = true := by decide +kernel

theorem checked_S433 (b : ℕ) (hl : 6062 ≤ b) (hh : b < 6076) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6062 ∨ b = 6063 ∨ b = 6064 ∨ b = 6065 ∨ b = 6066 ∨ b = 6067 ∨ b = 6068 ∨ b = 6069 ∨ b = 6070 ∨ b = 6071 ∨ b = 6072 ∨ b = 6073 ∨ b = 6074 ∨ b = 6075 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6062
  · exact block_6063
  · exact block_6064
  · exact block_6065
  · exact block_6066
  · exact block_6067
  · exact block_6068
  · exact block_6069
  · exact block_6070
  · exact block_6071
  · exact block_6072
  · exact block_6073
  · exact block_6074
  · exact block_6075

end BFAsymptotic.ExactNode.CachedNode22
