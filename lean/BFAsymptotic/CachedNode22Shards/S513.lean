import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7182 : block 7182 = true := by decide +kernel
private theorem block_7183 : block 7183 = true := by decide +kernel
private theorem block_7184 : block 7184 = true := by decide +kernel
private theorem block_7185 : block 7185 = true := by decide +kernel
private theorem block_7186 : block 7186 = true := by decide +kernel
private theorem block_7187 : block 7187 = true := by decide +kernel
private theorem block_7188 : block 7188 = true := by decide +kernel
private theorem block_7189 : block 7189 = true := by decide +kernel
private theorem block_7190 : block 7190 = true := by decide +kernel
private theorem block_7191 : block 7191 = true := by decide +kernel
private theorem block_7192 : block 7192 = true := by decide +kernel
private theorem block_7193 : block 7193 = true := by decide +kernel
private theorem block_7194 : block 7194 = true := by decide +kernel
private theorem block_7195 : block 7195 = true := by decide +kernel

theorem checked_S513 (b : ℕ) (hl : 7182 ≤ b) (hh : b < 7196) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7182 ∨ b = 7183 ∨ b = 7184 ∨ b = 7185 ∨ b = 7186 ∨ b = 7187 ∨ b = 7188 ∨ b = 7189 ∨ b = 7190 ∨ b = 7191 ∨ b = 7192 ∨ b = 7193 ∨ b = 7194 ∨ b = 7195 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7182
  · exact block_7183
  · exact block_7184
  · exact block_7185
  · exact block_7186
  · exact block_7187
  · exact block_7188
  · exact block_7189
  · exact block_7190
  · exact block_7191
  · exact block_7192
  · exact block_7193
  · exact block_7194
  · exact block_7195

end BFAsymptotic.ExactNode.CachedNode22
