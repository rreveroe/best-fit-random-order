import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_192 : block 192 = true := by decide +kernel
private theorem block_193 : block 193 = true := by decide +kernel
private theorem block_194 : block 194 = true := by decide +kernel
private theorem block_195 : block 195 = true := by decide +kernel
private theorem block_196 : block 196 = true := by decide +kernel
private theorem block_197 : block 197 = true := by decide +kernel
private theorem block_198 : block 198 = true := by decide +kernel
private theorem block_199 : block 199 = true := by decide +kernel

theorem checked_S024 (b : ℕ) (hl : 192 ≤ b) (hh : b < 200) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 192 ∨ b = 193 ∨ b = 194 ∨ b = 195 ∨ b = 196 ∨ b = 197 ∨ b = 198 ∨ b = 199 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_192
  · exact block_193
  · exact block_194
  · exact block_195
  · exact block_196
  · exact block_197
  · exact block_198
  · exact block_199

end BFAsymptotic.ExactNode.CachedNode10
