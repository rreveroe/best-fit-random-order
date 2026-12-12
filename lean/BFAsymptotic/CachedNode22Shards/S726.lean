import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10164 : block 10164 = true := by decide +kernel
private theorem block_10165 : block 10165 = true := by decide +kernel
private theorem block_10166 : block 10166 = true := by decide +kernel
private theorem block_10167 : block 10167 = true := by decide +kernel
private theorem block_10168 : block 10168 = true := by decide +kernel
private theorem block_10169 : block 10169 = true := by decide +kernel
private theorem block_10170 : block 10170 = true := by decide +kernel
private theorem block_10171 : block 10171 = true := by decide +kernel
private theorem block_10172 : block 10172 = true := by decide +kernel
private theorem block_10173 : block 10173 = true := by decide +kernel
private theorem block_10174 : block 10174 = true := by decide +kernel
private theorem block_10175 : block 10175 = true := by decide +kernel
private theorem block_10176 : block 10176 = true := by decide +kernel
private theorem block_10177 : block 10177 = true := by decide +kernel

theorem checked_S726 (b : ℕ) (hl : 10164 ≤ b) (hh : b < 10178) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10164 ∨ b = 10165 ∨ b = 10166 ∨ b = 10167 ∨ b = 10168 ∨ b = 10169 ∨ b = 10170 ∨ b = 10171 ∨ b = 10172 ∨ b = 10173 ∨ b = 10174 ∨ b = 10175 ∨ b = 10176 ∨ b = 10177 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10164
  · exact block_10165
  · exact block_10166
  · exact block_10167
  · exact block_10168
  · exact block_10169
  · exact block_10170
  · exact block_10171
  · exact block_10172
  · exact block_10173
  · exact block_10174
  · exact block_10175
  · exact block_10176
  · exact block_10177

end BFAsymptotic.ExactNode.CachedNode22
