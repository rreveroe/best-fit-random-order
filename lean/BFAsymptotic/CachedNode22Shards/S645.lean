import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9030 : block 9030 = true := by decide +kernel
private theorem block_9031 : block 9031 = true := by decide +kernel
private theorem block_9032 : block 9032 = true := by decide +kernel
private theorem block_9033 : block 9033 = true := by decide +kernel
private theorem block_9034 : block 9034 = true := by decide +kernel
private theorem block_9035 : block 9035 = true := by decide +kernel
private theorem block_9036 : block 9036 = true := by decide +kernel
private theorem block_9037 : block 9037 = true := by decide +kernel
private theorem block_9038 : block 9038 = true := by decide +kernel
private theorem block_9039 : block 9039 = true := by decide +kernel
private theorem block_9040 : block 9040 = true := by decide +kernel
private theorem block_9041 : block 9041 = true := by decide +kernel
private theorem block_9042 : block 9042 = true := by decide +kernel
private theorem block_9043 : block 9043 = true := by decide +kernel

theorem checked_S645 (b : ℕ) (hl : 9030 ≤ b) (hh : b < 9044) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9030 ∨ b = 9031 ∨ b = 9032 ∨ b = 9033 ∨ b = 9034 ∨ b = 9035 ∨ b = 9036 ∨ b = 9037 ∨ b = 9038 ∨ b = 9039 ∨ b = 9040 ∨ b = 9041 ∨ b = 9042 ∨ b = 9043 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9030
  · exact block_9031
  · exact block_9032
  · exact block_9033
  · exact block_9034
  · exact block_9035
  · exact block_9036
  · exact block_9037
  · exact block_9038
  · exact block_9039
  · exact block_9040
  · exact block_9041
  · exact block_9042
  · exact block_9043

end BFAsymptotic.ExactNode.CachedNode22
