import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10052 : block 10052 = true := by decide +kernel
private theorem block_10053 : block 10053 = true := by decide +kernel
private theorem block_10054 : block 10054 = true := by decide +kernel
private theorem block_10055 : block 10055 = true := by decide +kernel
private theorem block_10056 : block 10056 = true := by decide +kernel
private theorem block_10057 : block 10057 = true := by decide +kernel
private theorem block_10058 : block 10058 = true := by decide +kernel
private theorem block_10059 : block 10059 = true := by decide +kernel
private theorem block_10060 : block 10060 = true := by decide +kernel
private theorem block_10061 : block 10061 = true := by decide +kernel
private theorem block_10062 : block 10062 = true := by decide +kernel
private theorem block_10063 : block 10063 = true := by decide +kernel
private theorem block_10064 : block 10064 = true := by decide +kernel
private theorem block_10065 : block 10065 = true := by decide +kernel

theorem checked_S718 (b : ℕ) (hl : 10052 ≤ b) (hh : b < 10066) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10052 ∨ b = 10053 ∨ b = 10054 ∨ b = 10055 ∨ b = 10056 ∨ b = 10057 ∨ b = 10058 ∨ b = 10059 ∨ b = 10060 ∨ b = 10061 ∨ b = 10062 ∨ b = 10063 ∨ b = 10064 ∨ b = 10065 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10052
  · exact block_10053
  · exact block_10054
  · exact block_10055
  · exact block_10056
  · exact block_10057
  · exact block_10058
  · exact block_10059
  · exact block_10060
  · exact block_10061
  · exact block_10062
  · exact block_10063
  · exact block_10064
  · exact block_10065

end BFAsymptotic.ExactNode.CachedNode22
