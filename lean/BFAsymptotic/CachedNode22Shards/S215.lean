import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3010 : block 3010 = true := by decide +kernel
private theorem block_3011 : block 3011 = true := by decide +kernel
private theorem block_3012 : block 3012 = true := by decide +kernel
private theorem block_3013 : block 3013 = true := by decide +kernel
private theorem block_3014 : block 3014 = true := by decide +kernel
private theorem block_3015 : block 3015 = true := by decide +kernel
private theorem block_3016 : block 3016 = true := by decide +kernel
private theorem block_3017 : block 3017 = true := by decide +kernel
private theorem block_3018 : block 3018 = true := by decide +kernel
private theorem block_3019 : block 3019 = true := by decide +kernel
private theorem block_3020 : block 3020 = true := by decide +kernel
private theorem block_3021 : block 3021 = true := by decide +kernel
private theorem block_3022 : block 3022 = true := by decide +kernel
private theorem block_3023 : block 3023 = true := by decide +kernel

theorem checked_S215 (b : ℕ) (hl : 3010 ≤ b) (hh : b < 3024) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3010 ∨ b = 3011 ∨ b = 3012 ∨ b = 3013 ∨ b = 3014 ∨ b = 3015 ∨ b = 3016 ∨ b = 3017 ∨ b = 3018 ∨ b = 3019 ∨ b = 3020 ∨ b = 3021 ∨ b = 3022 ∨ b = 3023 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3010
  · exact block_3011
  · exact block_3012
  · exact block_3013
  · exact block_3014
  · exact block_3015
  · exact block_3016
  · exact block_3017
  · exact block_3018
  · exact block_3019
  · exact block_3020
  · exact block_3021
  · exact block_3022
  · exact block_3023

end BFAsymptotic.ExactNode.CachedNode22
