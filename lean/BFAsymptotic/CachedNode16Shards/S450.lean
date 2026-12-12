import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4050 : block 4050 = true := by decide +kernel
private theorem block_4051 : block 4051 = true := by decide +kernel
private theorem block_4052 : block 4052 = true := by decide +kernel
private theorem block_4053 : block 4053 = true := by decide +kernel
private theorem block_4054 : block 4054 = true := by decide +kernel
private theorem block_4055 : block 4055 = true := by decide +kernel
private theorem block_4056 : block 4056 = true := by decide +kernel
private theorem block_4057 : block 4057 = true := by decide +kernel
private theorem block_4058 : block 4058 = true := by decide +kernel

theorem checked_S450 (b : ℕ) (hl : 4050 ≤ b) (hh : b < 4059) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4050 ∨ b = 4051 ∨ b = 4052 ∨ b = 4053 ∨ b = 4054 ∨ b = 4055 ∨ b = 4056 ∨ b = 4057 ∨ b = 4058 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4050
  · exact block_4051
  · exact block_4052
  · exact block_4053
  · exact block_4054
  · exact block_4055
  · exact block_4056
  · exact block_4057
  · exact block_4058

end BFAsymptotic.ExactNode.CachedNode16
