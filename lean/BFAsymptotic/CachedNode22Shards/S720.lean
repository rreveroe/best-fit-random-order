import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10080 : block 10080 = true := by decide +kernel
private theorem block_10081 : block 10081 = true := by decide +kernel
private theorem block_10082 : block 10082 = true := by decide +kernel
private theorem block_10083 : block 10083 = true := by decide +kernel
private theorem block_10084 : block 10084 = true := by decide +kernel
private theorem block_10085 : block 10085 = true := by decide +kernel
private theorem block_10086 : block 10086 = true := by decide +kernel
private theorem block_10087 : block 10087 = true := by decide +kernel
private theorem block_10088 : block 10088 = true := by decide +kernel
private theorem block_10089 : block 10089 = true := by decide +kernel
private theorem block_10090 : block 10090 = true := by decide +kernel
private theorem block_10091 : block 10091 = true := by decide +kernel
private theorem block_10092 : block 10092 = true := by decide +kernel
private theorem block_10093 : block 10093 = true := by decide +kernel

theorem checked_S720 (b : ℕ) (hl : 10080 ≤ b) (hh : b < 10094) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10080 ∨ b = 10081 ∨ b = 10082 ∨ b = 10083 ∨ b = 10084 ∨ b = 10085 ∨ b = 10086 ∨ b = 10087 ∨ b = 10088 ∨ b = 10089 ∨ b = 10090 ∨ b = 10091 ∨ b = 10092 ∨ b = 10093 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10080
  · exact block_10081
  · exact block_10082
  · exact block_10083
  · exact block_10084
  · exact block_10085
  · exact block_10086
  · exact block_10087
  · exact block_10088
  · exact block_10089
  · exact block_10090
  · exact block_10091
  · exact block_10092
  · exact block_10093

end BFAsymptotic.ExactNode.CachedNode22
