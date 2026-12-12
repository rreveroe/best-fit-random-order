import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8064 : block 8064 = true := by decide +kernel
private theorem block_8065 : block 8065 = true := by decide +kernel
private theorem block_8066 : block 8066 = true := by decide +kernel
private theorem block_8067 : block 8067 = true := by decide +kernel
private theorem block_8068 : block 8068 = true := by decide +kernel
private theorem block_8069 : block 8069 = true := by decide +kernel
private theorem block_8070 : block 8070 = true := by decide +kernel
private theorem block_8071 : block 8071 = true := by decide +kernel
private theorem block_8072 : block 8072 = true := by decide +kernel
private theorem block_8073 : block 8073 = true := by decide +kernel
private theorem block_8074 : block 8074 = true := by decide +kernel
private theorem block_8075 : block 8075 = true := by decide +kernel
private theorem block_8076 : block 8076 = true := by decide +kernel
private theorem block_8077 : block 8077 = true := by decide +kernel

theorem checked_S576 (b : ℕ) (hl : 8064 ≤ b) (hh : b < 8078) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8064 ∨ b = 8065 ∨ b = 8066 ∨ b = 8067 ∨ b = 8068 ∨ b = 8069 ∨ b = 8070 ∨ b = 8071 ∨ b = 8072 ∨ b = 8073 ∨ b = 8074 ∨ b = 8075 ∨ b = 8076 ∨ b = 8077 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8064
  · exact block_8065
  · exact block_8066
  · exact block_8067
  · exact block_8068
  · exact block_8069
  · exact block_8070
  · exact block_8071
  · exact block_8072
  · exact block_8073
  · exact block_8074
  · exact block_8075
  · exact block_8076
  · exact block_8077

end BFAsymptotic.ExactNode.CachedNode22
