import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10178 : block 10178 = true := by decide +kernel
private theorem block_10179 : block 10179 = true := by decide +kernel
private theorem block_10180 : block 10180 = true := by decide +kernel
private theorem block_10181 : block 10181 = true := by decide +kernel
private theorem block_10182 : block 10182 = true := by decide +kernel
private theorem block_10183 : block 10183 = true := by decide +kernel
private theorem block_10184 : block 10184 = true := by decide +kernel
private theorem block_10185 : block 10185 = true := by decide +kernel
private theorem block_10186 : block 10186 = true := by decide +kernel
private theorem block_10187 : block 10187 = true := by decide +kernel
private theorem block_10188 : block 10188 = true := by decide +kernel
private theorem block_10189 : block 10189 = true := by decide +kernel
private theorem block_10190 : block 10190 = true := by decide +kernel
private theorem block_10191 : block 10191 = true := by decide +kernel

theorem checked_S727 (b : ℕ) (hl : 10178 ≤ b) (hh : b < 10192) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10178 ∨ b = 10179 ∨ b = 10180 ∨ b = 10181 ∨ b = 10182 ∨ b = 10183 ∨ b = 10184 ∨ b = 10185 ∨ b = 10186 ∨ b = 10187 ∨ b = 10188 ∨ b = 10189 ∨ b = 10190 ∨ b = 10191 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10178
  · exact block_10179
  · exact block_10180
  · exact block_10181
  · exact block_10182
  · exact block_10183
  · exact block_10184
  · exact block_10185
  · exact block_10186
  · exact block_10187
  · exact block_10188
  · exact block_10189
  · exact block_10190
  · exact block_10191

end BFAsymptotic.ExactNode.CachedNode22
