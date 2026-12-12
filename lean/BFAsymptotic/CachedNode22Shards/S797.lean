import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11158 : block 11158 = true := by decide +kernel
private theorem block_11159 : block 11159 = true := by decide +kernel
private theorem block_11160 : block 11160 = true := by decide +kernel
private theorem block_11161 : block 11161 = true := by decide +kernel
private theorem block_11162 : block 11162 = true := by decide +kernel
private theorem block_11163 : block 11163 = true := by decide +kernel
private theorem block_11164 : block 11164 = true := by decide +kernel
private theorem block_11165 : block 11165 = true := by decide +kernel
private theorem block_11166 : block 11166 = true := by decide +kernel
private theorem block_11167 : block 11167 = true := by decide +kernel
private theorem block_11168 : block 11168 = true := by decide +kernel
private theorem block_11169 : block 11169 = true := by decide +kernel
private theorem block_11170 : block 11170 = true := by decide +kernel
private theorem block_11171 : block 11171 = true := by decide +kernel

theorem checked_S797 (b : ℕ) (hl : 11158 ≤ b) (hh : b < 11172) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11158 ∨ b = 11159 ∨ b = 11160 ∨ b = 11161 ∨ b = 11162 ∨ b = 11163 ∨ b = 11164 ∨ b = 11165 ∨ b = 11166 ∨ b = 11167 ∨ b = 11168 ∨ b = 11169 ∨ b = 11170 ∨ b = 11171 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11158
  · exact block_11159
  · exact block_11160
  · exact block_11161
  · exact block_11162
  · exact block_11163
  · exact block_11164
  · exact block_11165
  · exact block_11166
  · exact block_11167
  · exact block_11168
  · exact block_11169
  · exact block_11170
  · exact block_11171

end BFAsymptotic.ExactNode.CachedNode22
