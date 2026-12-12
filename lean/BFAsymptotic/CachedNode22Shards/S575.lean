import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8050 : block 8050 = true := by decide +kernel
private theorem block_8051 : block 8051 = true := by decide +kernel
private theorem block_8052 : block 8052 = true := by decide +kernel
private theorem block_8053 : block 8053 = true := by decide +kernel
private theorem block_8054 : block 8054 = true := by decide +kernel
private theorem block_8055 : block 8055 = true := by decide +kernel
private theorem block_8056 : block 8056 = true := by decide +kernel
private theorem block_8057 : block 8057 = true := by decide +kernel
private theorem block_8058 : block 8058 = true := by decide +kernel
private theorem block_8059 : block 8059 = true := by decide +kernel
private theorem block_8060 : block 8060 = true := by decide +kernel
private theorem block_8061 : block 8061 = true := by decide +kernel
private theorem block_8062 : block 8062 = true := by decide +kernel
private theorem block_8063 : block 8063 = true := by decide +kernel

theorem checked_S575 (b : ℕ) (hl : 8050 ≤ b) (hh : b < 8064) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8050 ∨ b = 8051 ∨ b = 8052 ∨ b = 8053 ∨ b = 8054 ∨ b = 8055 ∨ b = 8056 ∨ b = 8057 ∨ b = 8058 ∨ b = 8059 ∨ b = 8060 ∨ b = 8061 ∨ b = 8062 ∨ b = 8063 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8050
  · exact block_8051
  · exact block_8052
  · exact block_8053
  · exact block_8054
  · exact block_8055
  · exact block_8056
  · exact block_8057
  · exact block_8058
  · exact block_8059
  · exact block_8060
  · exact block_8061
  · exact block_8062
  · exact block_8063

end BFAsymptotic.ExactNode.CachedNode22
