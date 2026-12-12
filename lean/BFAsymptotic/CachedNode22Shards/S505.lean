import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7070 : block 7070 = true := by decide +kernel
private theorem block_7071 : block 7071 = true := by decide +kernel
private theorem block_7072 : block 7072 = true := by decide +kernel
private theorem block_7073 : block 7073 = true := by decide +kernel
private theorem block_7074 : block 7074 = true := by decide +kernel
private theorem block_7075 : block 7075 = true := by decide +kernel
private theorem block_7076 : block 7076 = true := by decide +kernel
private theorem block_7077 : block 7077 = true := by decide +kernel
private theorem block_7078 : block 7078 = true := by decide +kernel
private theorem block_7079 : block 7079 = true := by decide +kernel
private theorem block_7080 : block 7080 = true := by decide +kernel
private theorem block_7081 : block 7081 = true := by decide +kernel
private theorem block_7082 : block 7082 = true := by decide +kernel
private theorem block_7083 : block 7083 = true := by decide +kernel

theorem checked_S505 (b : ℕ) (hl : 7070 ≤ b) (hh : b < 7084) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7070 ∨ b = 7071 ∨ b = 7072 ∨ b = 7073 ∨ b = 7074 ∨ b = 7075 ∨ b = 7076 ∨ b = 7077 ∨ b = 7078 ∨ b = 7079 ∨ b = 7080 ∨ b = 7081 ∨ b = 7082 ∨ b = 7083 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7070
  · exact block_7071
  · exact block_7072
  · exact block_7073
  · exact block_7074
  · exact block_7075
  · exact block_7076
  · exact block_7077
  · exact block_7078
  · exact block_7079
  · exact block_7080
  · exact block_7081
  · exact block_7082
  · exact block_7083

end BFAsymptotic.ExactNode.CachedNode22
