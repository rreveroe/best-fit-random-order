import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10010 : block 10010 = true := by decide +kernel
private theorem block_10011 : block 10011 = true := by decide +kernel
private theorem block_10012 : block 10012 = true := by decide +kernel
private theorem block_10013 : block 10013 = true := by decide +kernel
private theorem block_10014 : block 10014 = true := by decide +kernel
private theorem block_10015 : block 10015 = true := by decide +kernel
private theorem block_10016 : block 10016 = true := by decide +kernel
private theorem block_10017 : block 10017 = true := by decide +kernel
private theorem block_10018 : block 10018 = true := by decide +kernel
private theorem block_10019 : block 10019 = true := by decide +kernel
private theorem block_10020 : block 10020 = true := by decide +kernel
private theorem block_10021 : block 10021 = true := by decide +kernel
private theorem block_10022 : block 10022 = true := by decide +kernel
private theorem block_10023 : block 10023 = true := by decide +kernel

theorem checked_S715 (b : ℕ) (hl : 10010 ≤ b) (hh : b < 10024) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10010 ∨ b = 10011 ∨ b = 10012 ∨ b = 10013 ∨ b = 10014 ∨ b = 10015 ∨ b = 10016 ∨ b = 10017 ∨ b = 10018 ∨ b = 10019 ∨ b = 10020 ∨ b = 10021 ∨ b = 10022 ∨ b = 10023 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10010
  · exact block_10011
  · exact block_10012
  · exact block_10013
  · exact block_10014
  · exact block_10015
  · exact block_10016
  · exact block_10017
  · exact block_10018
  · exact block_10019
  · exact block_10020
  · exact block_10021
  · exact block_10022
  · exact block_10023

end BFAsymptotic.ExactNode.CachedNode22
