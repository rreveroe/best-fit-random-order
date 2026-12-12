import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11074 : block 11074 = true := by decide +kernel
private theorem block_11075 : block 11075 = true := by decide +kernel
private theorem block_11076 : block 11076 = true := by decide +kernel
private theorem block_11077 : block 11077 = true := by decide +kernel
private theorem block_11078 : block 11078 = true := by decide +kernel
private theorem block_11079 : block 11079 = true := by decide +kernel
private theorem block_11080 : block 11080 = true := by decide +kernel
private theorem block_11081 : block 11081 = true := by decide +kernel
private theorem block_11082 : block 11082 = true := by decide +kernel
private theorem block_11083 : block 11083 = true := by decide +kernel
private theorem block_11084 : block 11084 = true := by decide +kernel
private theorem block_11085 : block 11085 = true := by decide +kernel
private theorem block_11086 : block 11086 = true := by decide +kernel
private theorem block_11087 : block 11087 = true := by decide +kernel

theorem checked_S791 (b : ℕ) (hl : 11074 ≤ b) (hh : b < 11088) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11074 ∨ b = 11075 ∨ b = 11076 ∨ b = 11077 ∨ b = 11078 ∨ b = 11079 ∨ b = 11080 ∨ b = 11081 ∨ b = 11082 ∨ b = 11083 ∨ b = 11084 ∨ b = 11085 ∨ b = 11086 ∨ b = 11087 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11074
  · exact block_11075
  · exact block_11076
  · exact block_11077
  · exact block_11078
  · exact block_11079
  · exact block_11080
  · exact block_11081
  · exact block_11082
  · exact block_11083
  · exact block_11084
  · exact block_11085
  · exact block_11086
  · exact block_11087

end BFAsymptotic.ExactNode.CachedNode22
