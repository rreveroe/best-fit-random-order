import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1008 : block 1008 = true := by decide +kernel
private theorem block_1009 : block 1009 = true := by decide +kernel
private theorem block_1010 : block 1010 = true := by decide +kernel
private theorem block_1011 : block 1011 = true := by decide +kernel
private theorem block_1012 : block 1012 = true := by decide +kernel
private theorem block_1013 : block 1013 = true := by decide +kernel
private theorem block_1014 : block 1014 = true := by decide +kernel
private theorem block_1015 : block 1015 = true := by decide +kernel
private theorem block_1016 : block 1016 = true := by decide +kernel
private theorem block_1017 : block 1017 = true := by decide +kernel
private theorem block_1018 : block 1018 = true := by decide +kernel
private theorem block_1019 : block 1019 = true := by decide +kernel
private theorem block_1020 : block 1020 = true := by decide +kernel
private theorem block_1021 : block 1021 = true := by decide +kernel

theorem checked_S072 (b : ℕ) (hl : 1008 ≤ b) (hh : b < 1022) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1008 ∨ b = 1009 ∨ b = 1010 ∨ b = 1011 ∨ b = 1012 ∨ b = 1013 ∨ b = 1014 ∨ b = 1015 ∨ b = 1016 ∨ b = 1017 ∨ b = 1018 ∨ b = 1019 ∨ b = 1020 ∨ b = 1021 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1008
  · exact block_1009
  · exact block_1010
  · exact block_1011
  · exact block_1012
  · exact block_1013
  · exact block_1014
  · exact block_1015
  · exact block_1016
  · exact block_1017
  · exact block_1018
  · exact block_1019
  · exact block_1020
  · exact block_1021

end BFAsymptotic.ExactNode.CachedNode22
