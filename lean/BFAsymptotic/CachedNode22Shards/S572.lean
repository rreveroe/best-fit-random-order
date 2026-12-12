import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8008 : block 8008 = true := by decide +kernel
private theorem block_8009 : block 8009 = true := by decide +kernel
private theorem block_8010 : block 8010 = true := by decide +kernel
private theorem block_8011 : block 8011 = true := by decide +kernel
private theorem block_8012 : block 8012 = true := by decide +kernel
private theorem block_8013 : block 8013 = true := by decide +kernel
private theorem block_8014 : block 8014 = true := by decide +kernel
private theorem block_8015 : block 8015 = true := by decide +kernel
private theorem block_8016 : block 8016 = true := by decide +kernel
private theorem block_8017 : block 8017 = true := by decide +kernel
private theorem block_8018 : block 8018 = true := by decide +kernel
private theorem block_8019 : block 8019 = true := by decide +kernel
private theorem block_8020 : block 8020 = true := by decide +kernel
private theorem block_8021 : block 8021 = true := by decide +kernel

theorem checked_S572 (b : ℕ) (hl : 8008 ≤ b) (hh : b < 8022) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8008 ∨ b = 8009 ∨ b = 8010 ∨ b = 8011 ∨ b = 8012 ∨ b = 8013 ∨ b = 8014 ∨ b = 8015 ∨ b = 8016 ∨ b = 8017 ∨ b = 8018 ∨ b = 8019 ∨ b = 8020 ∨ b = 8021 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8008
  · exact block_8009
  · exact block_8010
  · exact block_8011
  · exact block_8012
  · exact block_8013
  · exact block_8014
  · exact block_8015
  · exact block_8016
  · exact block_8017
  · exact block_8018
  · exact block_8019
  · exact block_8020
  · exact block_8021

end BFAsymptotic.ExactNode.CachedNode22
