import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5026 : block 5026 = true := by decide +kernel
private theorem block_5027 : block 5027 = true := by decide +kernel
private theorem block_5028 : block 5028 = true := by decide +kernel
private theorem block_5029 : block 5029 = true := by decide +kernel
private theorem block_5030 : block 5030 = true := by decide +kernel
private theorem block_5031 : block 5031 = true := by decide +kernel
private theorem block_5032 : block 5032 = true := by decide +kernel
private theorem block_5033 : block 5033 = true := by decide +kernel
private theorem block_5034 : block 5034 = true := by decide +kernel
private theorem block_5035 : block 5035 = true := by decide +kernel
private theorem block_5036 : block 5036 = true := by decide +kernel
private theorem block_5037 : block 5037 = true := by decide +kernel
private theorem block_5038 : block 5038 = true := by decide +kernel
private theorem block_5039 : block 5039 = true := by decide +kernel

theorem checked_S359 (b : ℕ) (hl : 5026 ≤ b) (hh : b < 5040) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5026 ∨ b = 5027 ∨ b = 5028 ∨ b = 5029 ∨ b = 5030 ∨ b = 5031 ∨ b = 5032 ∨ b = 5033 ∨ b = 5034 ∨ b = 5035 ∨ b = 5036 ∨ b = 5037 ∨ b = 5038 ∨ b = 5039 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5026
  · exact block_5027
  · exact block_5028
  · exact block_5029
  · exact block_5030
  · exact block_5031
  · exact block_5032
  · exact block_5033
  · exact block_5034
  · exact block_5035
  · exact block_5036
  · exact block_5037
  · exact block_5038
  · exact block_5039

end BFAsymptotic.ExactNode.CachedNode22
