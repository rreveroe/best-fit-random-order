import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5054 : block 5054 = true := by decide +kernel
private theorem block_5055 : block 5055 = true := by decide +kernel
private theorem block_5056 : block 5056 = true := by decide +kernel
private theorem block_5057 : block 5057 = true := by decide +kernel
private theorem block_5058 : block 5058 = true := by decide +kernel
private theorem block_5059 : block 5059 = true := by decide +kernel
private theorem block_5060 : block 5060 = true := by decide +kernel
private theorem block_5061 : block 5061 = true := by decide +kernel
private theorem block_5062 : block 5062 = true := by decide +kernel
private theorem block_5063 : block 5063 = true := by decide +kernel
private theorem block_5064 : block 5064 = true := by decide +kernel
private theorem block_5065 : block 5065 = true := by decide +kernel
private theorem block_5066 : block 5066 = true := by decide +kernel
private theorem block_5067 : block 5067 = true := by decide +kernel

theorem checked_S361 (b : ℕ) (hl : 5054 ≤ b) (hh : b < 5068) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5054 ∨ b = 5055 ∨ b = 5056 ∨ b = 5057 ∨ b = 5058 ∨ b = 5059 ∨ b = 5060 ∨ b = 5061 ∨ b = 5062 ∨ b = 5063 ∨ b = 5064 ∨ b = 5065 ∨ b = 5066 ∨ b = 5067 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5054
  · exact block_5055
  · exact block_5056
  · exact block_5057
  · exact block_5058
  · exact block_5059
  · exact block_5060
  · exact block_5061
  · exact block_5062
  · exact block_5063
  · exact block_5064
  · exact block_5065
  · exact block_5066
  · exact block_5067

end BFAsymptotic.ExactNode.CachedNode22
