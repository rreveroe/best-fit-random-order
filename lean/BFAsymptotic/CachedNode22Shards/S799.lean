import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11186 : block 11186 = true := by decide +kernel
private theorem block_11187 : block 11187 = true := by decide +kernel
private theorem block_11188 : block 11188 = true := by decide +kernel
private theorem block_11189 : block 11189 = true := by decide +kernel
private theorem block_11190 : block 11190 = true := by decide +kernel
private theorem block_11191 : block 11191 = true := by decide +kernel
private theorem block_11192 : block 11192 = true := by decide +kernel
private theorem block_11193 : block 11193 = true := by decide +kernel
private theorem block_11194 : block 11194 = true := by decide +kernel
private theorem block_11195 : block 11195 = true := by decide +kernel
private theorem block_11196 : block 11196 = true := by decide +kernel
private theorem block_11197 : block 11197 = true := by decide +kernel
private theorem block_11198 : block 11198 = true := by decide +kernel
private theorem block_11199 : block 11199 = true := by decide +kernel

theorem checked_S799 (b : ℕ) (hl : 11186 ≤ b) (hh : b < 11200) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11186 ∨ b = 11187 ∨ b = 11188 ∨ b = 11189 ∨ b = 11190 ∨ b = 11191 ∨ b = 11192 ∨ b = 11193 ∨ b = 11194 ∨ b = 11195 ∨ b = 11196 ∨ b = 11197 ∨ b = 11198 ∨ b = 11199 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11186
  · exact block_11187
  · exact block_11188
  · exact block_11189
  · exact block_11190
  · exact block_11191
  · exact block_11192
  · exact block_11193
  · exact block_11194
  · exact block_11195
  · exact block_11196
  · exact block_11197
  · exact block_11198
  · exact block_11199

end BFAsymptotic.ExactNode.CachedNode22
