import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5082 : block 5082 = true := by decide +kernel
private theorem block_5083 : block 5083 = true := by decide +kernel
private theorem block_5084 : block 5084 = true := by decide +kernel
private theorem block_5085 : block 5085 = true := by decide +kernel
private theorem block_5086 : block 5086 = true := by decide +kernel
private theorem block_5087 : block 5087 = true := by decide +kernel
private theorem block_5088 : block 5088 = true := by decide +kernel
private theorem block_5089 : block 5089 = true := by decide +kernel
private theorem block_5090 : block 5090 = true := by decide +kernel
private theorem block_5091 : block 5091 = true := by decide +kernel
private theorem block_5092 : block 5092 = true := by decide +kernel
private theorem block_5093 : block 5093 = true := by decide +kernel
private theorem block_5094 : block 5094 = true := by decide +kernel
private theorem block_5095 : block 5095 = true := by decide +kernel

theorem checked_S363 (b : ℕ) (hl : 5082 ≤ b) (hh : b < 5096) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5082 ∨ b = 5083 ∨ b = 5084 ∨ b = 5085 ∨ b = 5086 ∨ b = 5087 ∨ b = 5088 ∨ b = 5089 ∨ b = 5090 ∨ b = 5091 ∨ b = 5092 ∨ b = 5093 ∨ b = 5094 ∨ b = 5095 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5082
  · exact block_5083
  · exact block_5084
  · exact block_5085
  · exact block_5086
  · exact block_5087
  · exact block_5088
  · exact block_5089
  · exact block_5090
  · exact block_5091
  · exact block_5092
  · exact block_5093
  · exact block_5094
  · exact block_5095

end BFAsymptotic.ExactNode.CachedNode22
