import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7098 : block 7098 = true := by decide +kernel
private theorem block_7099 : block 7099 = true := by decide +kernel
private theorem block_7100 : block 7100 = true := by decide +kernel
private theorem block_7101 : block 7101 = true := by decide +kernel
private theorem block_7102 : block 7102 = true := by decide +kernel
private theorem block_7103 : block 7103 = true := by decide +kernel
private theorem block_7104 : block 7104 = true := by decide +kernel
private theorem block_7105 : block 7105 = true := by decide +kernel
private theorem block_7106 : block 7106 = true := by decide +kernel
private theorem block_7107 : block 7107 = true := by decide +kernel
private theorem block_7108 : block 7108 = true := by decide +kernel
private theorem block_7109 : block 7109 = true := by decide +kernel
private theorem block_7110 : block 7110 = true := by decide +kernel
private theorem block_7111 : block 7111 = true := by decide +kernel

theorem checked_S507 (b : ℕ) (hl : 7098 ≤ b) (hh : b < 7112) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7098 ∨ b = 7099 ∨ b = 7100 ∨ b = 7101 ∨ b = 7102 ∨ b = 7103 ∨ b = 7104 ∨ b = 7105 ∨ b = 7106 ∨ b = 7107 ∨ b = 7108 ∨ b = 7109 ∨ b = 7110 ∨ b = 7111 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7098
  · exact block_7099
  · exact block_7100
  · exact block_7101
  · exact block_7102
  · exact block_7103
  · exact block_7104
  · exact block_7105
  · exact block_7106
  · exact block_7107
  · exact block_7108
  · exact block_7109
  · exact block_7110
  · exact block_7111

end BFAsymptotic.ExactNode.CachedNode22
