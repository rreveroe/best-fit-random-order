import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6076 : block 6076 = true := by decide +kernel
private theorem block_6077 : block 6077 = true := by decide +kernel
private theorem block_6078 : block 6078 = true := by decide +kernel
private theorem block_6079 : block 6079 = true := by decide +kernel
private theorem block_6080 : block 6080 = true := by decide +kernel
private theorem block_6081 : block 6081 = true := by decide +kernel
private theorem block_6082 : block 6082 = true := by decide +kernel
private theorem block_6083 : block 6083 = true := by decide +kernel
private theorem block_6084 : block 6084 = true := by decide +kernel
private theorem block_6085 : block 6085 = true := by decide +kernel
private theorem block_6086 : block 6086 = true := by decide +kernel
private theorem block_6087 : block 6087 = true := by decide +kernel
private theorem block_6088 : block 6088 = true := by decide +kernel
private theorem block_6089 : block 6089 = true := by decide +kernel

theorem checked_S434 (b : ℕ) (hl : 6076 ≤ b) (hh : b < 6090) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6076 ∨ b = 6077 ∨ b = 6078 ∨ b = 6079 ∨ b = 6080 ∨ b = 6081 ∨ b = 6082 ∨ b = 6083 ∨ b = 6084 ∨ b = 6085 ∨ b = 6086 ∨ b = 6087 ∨ b = 6088 ∨ b = 6089 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6076
  · exact block_6077
  · exact block_6078
  · exact block_6079
  · exact block_6080
  · exact block_6081
  · exact block_6082
  · exact block_6083
  · exact block_6084
  · exact block_6085
  · exact block_6086
  · exact block_6087
  · exact block_6088
  · exact block_6089

end BFAsymptotic.ExactNode.CachedNode22
