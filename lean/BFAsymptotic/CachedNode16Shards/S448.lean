import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4032 : block 4032 = true := by decide +kernel
private theorem block_4033 : block 4033 = true := by decide +kernel
private theorem block_4034 : block 4034 = true := by decide +kernel
private theorem block_4035 : block 4035 = true := by decide +kernel
private theorem block_4036 : block 4036 = true := by decide +kernel
private theorem block_4037 : block 4037 = true := by decide +kernel
private theorem block_4038 : block 4038 = true := by decide +kernel
private theorem block_4039 : block 4039 = true := by decide +kernel
private theorem block_4040 : block 4040 = true := by decide +kernel

theorem checked_S448 (b : ℕ) (hl : 4032 ≤ b) (hh : b < 4041) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4032 ∨ b = 4033 ∨ b = 4034 ∨ b = 4035 ∨ b = 4036 ∨ b = 4037 ∨ b = 4038 ∨ b = 4039 ∨ b = 4040 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4032
  · exact block_4033
  · exact block_4034
  · exact block_4035
  · exact block_4036
  · exact block_4037
  · exact block_4038
  · exact block_4039
  · exact block_4040

end BFAsymptotic.ExactNode.CachedNode16
