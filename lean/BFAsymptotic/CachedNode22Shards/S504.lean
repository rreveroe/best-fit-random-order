import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7056 : block 7056 = true := by decide +kernel
private theorem block_7057 : block 7057 = true := by decide +kernel
private theorem block_7058 : block 7058 = true := by decide +kernel
private theorem block_7059 : block 7059 = true := by decide +kernel
private theorem block_7060 : block 7060 = true := by decide +kernel
private theorem block_7061 : block 7061 = true := by decide +kernel
private theorem block_7062 : block 7062 = true := by decide +kernel
private theorem block_7063 : block 7063 = true := by decide +kernel
private theorem block_7064 : block 7064 = true := by decide +kernel
private theorem block_7065 : block 7065 = true := by decide +kernel
private theorem block_7066 : block 7066 = true := by decide +kernel
private theorem block_7067 : block 7067 = true := by decide +kernel
private theorem block_7068 : block 7068 = true := by decide +kernel
private theorem block_7069 : block 7069 = true := by decide +kernel

theorem checked_S504 (b : ℕ) (hl : 7056 ≤ b) (hh : b < 7070) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7056 ∨ b = 7057 ∨ b = 7058 ∨ b = 7059 ∨ b = 7060 ∨ b = 7061 ∨ b = 7062 ∨ b = 7063 ∨ b = 7064 ∨ b = 7065 ∨ b = 7066 ∨ b = 7067 ∨ b = 7068 ∨ b = 7069 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7056
  · exact block_7057
  · exact block_7058
  · exact block_7059
  · exact block_7060
  · exact block_7061
  · exact block_7062
  · exact block_7063
  · exact block_7064
  · exact block_7065
  · exact block_7066
  · exact block_7067
  · exact block_7068
  · exact block_7069

end BFAsymptotic.ExactNode.CachedNode22
