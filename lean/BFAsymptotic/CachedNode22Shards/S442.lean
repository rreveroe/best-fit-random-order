import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6188 : block 6188 = true := by decide +kernel
private theorem block_6189 : block 6189 = true := by decide +kernel
private theorem block_6190 : block 6190 = true := by decide +kernel
private theorem block_6191 : block 6191 = true := by decide +kernel
private theorem block_6192 : block 6192 = true := by decide +kernel
private theorem block_6193 : block 6193 = true := by decide +kernel
private theorem block_6194 : block 6194 = true := by decide +kernel
private theorem block_6195 : block 6195 = true := by decide +kernel
private theorem block_6196 : block 6196 = true := by decide +kernel
private theorem block_6197 : block 6197 = true := by decide +kernel
private theorem block_6198 : block 6198 = true := by decide +kernel
private theorem block_6199 : block 6199 = true := by decide +kernel
private theorem block_6200 : block 6200 = true := by decide +kernel
private theorem block_6201 : block 6201 = true := by decide +kernel

theorem checked_S442 (b : ℕ) (hl : 6188 ≤ b) (hh : b < 6202) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6188 ∨ b = 6189 ∨ b = 6190 ∨ b = 6191 ∨ b = 6192 ∨ b = 6193 ∨ b = 6194 ∨ b = 6195 ∨ b = 6196 ∨ b = 6197 ∨ b = 6198 ∨ b = 6199 ∨ b = 6200 ∨ b = 6201 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6188
  · exact block_6189
  · exact block_6190
  · exact block_6191
  · exact block_6192
  · exact block_6193
  · exact block_6194
  · exact block_6195
  · exact block_6196
  · exact block_6197
  · exact block_6198
  · exact block_6199
  · exact block_6200
  · exact block_6201

end BFAsymptotic.ExactNode.CachedNode22
