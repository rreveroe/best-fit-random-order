import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7014 : block 7014 = true := by decide +kernel
private theorem block_7015 : block 7015 = true := by decide +kernel
private theorem block_7016 : block 7016 = true := by decide +kernel
private theorem block_7017 : block 7017 = true := by decide +kernel
private theorem block_7018 : block 7018 = true := by decide +kernel
private theorem block_7019 : block 7019 = true := by decide +kernel
private theorem block_7020 : block 7020 = true := by decide +kernel
private theorem block_7021 : block 7021 = true := by decide +kernel
private theorem block_7022 : block 7022 = true := by decide +kernel
private theorem block_7023 : block 7023 = true := by decide +kernel
private theorem block_7024 : block 7024 = true := by decide +kernel
private theorem block_7025 : block 7025 = true := by decide +kernel
private theorem block_7026 : block 7026 = true := by decide +kernel
private theorem block_7027 : block 7027 = true := by decide +kernel

theorem checked_S501 (b : ℕ) (hl : 7014 ≤ b) (hh : b < 7028) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7014 ∨ b = 7015 ∨ b = 7016 ∨ b = 7017 ∨ b = 7018 ∨ b = 7019 ∨ b = 7020 ∨ b = 7021 ∨ b = 7022 ∨ b = 7023 ∨ b = 7024 ∨ b = 7025 ∨ b = 7026 ∨ b = 7027 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7014
  · exact block_7015
  · exact block_7016
  · exact block_7017
  · exact block_7018
  · exact block_7019
  · exact block_7020
  · exact block_7021
  · exact block_7022
  · exact block_7023
  · exact block_7024
  · exact block_7025
  · exact block_7026
  · exact block_7027

end BFAsymptotic.ExactNode.CachedNode22
