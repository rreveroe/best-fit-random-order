import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6174 : block 6174 = true := by decide +kernel
private theorem block_6175 : block 6175 = true := by decide +kernel
private theorem block_6176 : block 6176 = true := by decide +kernel
private theorem block_6177 : block 6177 = true := by decide +kernel
private theorem block_6178 : block 6178 = true := by decide +kernel
private theorem block_6179 : block 6179 = true := by decide +kernel
private theorem block_6180 : block 6180 = true := by decide +kernel
private theorem block_6181 : block 6181 = true := by decide +kernel
private theorem block_6182 : block 6182 = true := by decide +kernel
private theorem block_6183 : block 6183 = true := by decide +kernel
private theorem block_6184 : block 6184 = true := by decide +kernel
private theorem block_6185 : block 6185 = true := by decide +kernel
private theorem block_6186 : block 6186 = true := by decide +kernel
private theorem block_6187 : block 6187 = true := by decide +kernel

theorem checked_S441 (b : ℕ) (hl : 6174 ≤ b) (hh : b < 6188) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6174 ∨ b = 6175 ∨ b = 6176 ∨ b = 6177 ∨ b = 6178 ∨ b = 6179 ∨ b = 6180 ∨ b = 6181 ∨ b = 6182 ∨ b = 6183 ∨ b = 6184 ∨ b = 6185 ∨ b = 6186 ∨ b = 6187 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6174
  · exact block_6175
  · exact block_6176
  · exact block_6177
  · exact block_6178
  · exact block_6179
  · exact block_6180
  · exact block_6181
  · exact block_6182
  · exact block_6183
  · exact block_6184
  · exact block_6185
  · exact block_6186
  · exact block_6187

end BFAsymptotic.ExactNode.CachedNode22
