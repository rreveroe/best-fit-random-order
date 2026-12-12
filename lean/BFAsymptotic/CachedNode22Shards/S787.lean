import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11018 : block 11018 = true := by decide +kernel
private theorem block_11019 : block 11019 = true := by decide +kernel
private theorem block_11020 : block 11020 = true := by decide +kernel
private theorem block_11021 : block 11021 = true := by decide +kernel
private theorem block_11022 : block 11022 = true := by decide +kernel
private theorem block_11023 : block 11023 = true := by decide +kernel
private theorem block_11024 : block 11024 = true := by decide +kernel
private theorem block_11025 : block 11025 = true := by decide +kernel
private theorem block_11026 : block 11026 = true := by decide +kernel
private theorem block_11027 : block 11027 = true := by decide +kernel
private theorem block_11028 : block 11028 = true := by decide +kernel
private theorem block_11029 : block 11029 = true := by decide +kernel
private theorem block_11030 : block 11030 = true := by decide +kernel
private theorem block_11031 : block 11031 = true := by decide +kernel

theorem checked_S787 (b : ℕ) (hl : 11018 ≤ b) (hh : b < 11032) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11018 ∨ b = 11019 ∨ b = 11020 ∨ b = 11021 ∨ b = 11022 ∨ b = 11023 ∨ b = 11024 ∨ b = 11025 ∨ b = 11026 ∨ b = 11027 ∨ b = 11028 ∨ b = 11029 ∨ b = 11030 ∨ b = 11031 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11018
  · exact block_11019
  · exact block_11020
  · exact block_11021
  · exact block_11022
  · exact block_11023
  · exact block_11024
  · exact block_11025
  · exact block_11026
  · exact block_11027
  · exact block_11028
  · exact block_11029
  · exact block_11030
  · exact block_11031

end BFAsymptotic.ExactNode.CachedNode22
