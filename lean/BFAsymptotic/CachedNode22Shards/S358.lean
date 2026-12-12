import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5012 : block 5012 = true := by decide +kernel
private theorem block_5013 : block 5013 = true := by decide +kernel
private theorem block_5014 : block 5014 = true := by decide +kernel
private theorem block_5015 : block 5015 = true := by decide +kernel
private theorem block_5016 : block 5016 = true := by decide +kernel
private theorem block_5017 : block 5017 = true := by decide +kernel
private theorem block_5018 : block 5018 = true := by decide +kernel
private theorem block_5019 : block 5019 = true := by decide +kernel
private theorem block_5020 : block 5020 = true := by decide +kernel
private theorem block_5021 : block 5021 = true := by decide +kernel
private theorem block_5022 : block 5022 = true := by decide +kernel
private theorem block_5023 : block 5023 = true := by decide +kernel
private theorem block_5024 : block 5024 = true := by decide +kernel
private theorem block_5025 : block 5025 = true := by decide +kernel

theorem checked_S358 (b : ℕ) (hl : 5012 ≤ b) (hh : b < 5026) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5012 ∨ b = 5013 ∨ b = 5014 ∨ b = 5015 ∨ b = 5016 ∨ b = 5017 ∨ b = 5018 ∨ b = 5019 ∨ b = 5020 ∨ b = 5021 ∨ b = 5022 ∨ b = 5023 ∨ b = 5024 ∨ b = 5025 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5012
  · exact block_5013
  · exact block_5014
  · exact block_5015
  · exact block_5016
  · exact block_5017
  · exact block_5018
  · exact block_5019
  · exact block_5020
  · exact block_5021
  · exact block_5022
  · exact block_5023
  · exact block_5024
  · exact block_5025

end BFAsymptotic.ExactNode.CachedNode22
