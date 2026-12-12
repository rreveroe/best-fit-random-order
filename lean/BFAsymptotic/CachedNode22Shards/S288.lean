import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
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
private theorem block_4041 : block 4041 = true := by decide +kernel
private theorem block_4042 : block 4042 = true := by decide +kernel
private theorem block_4043 : block 4043 = true := by decide +kernel
private theorem block_4044 : block 4044 = true := by decide +kernel
private theorem block_4045 : block 4045 = true := by decide +kernel

theorem checked_S288 (b : ℕ) (hl : 4032 ≤ b) (hh : b < 4046) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4032 ∨ b = 4033 ∨ b = 4034 ∨ b = 4035 ∨ b = 4036 ∨ b = 4037 ∨ b = 4038 ∨ b = 4039 ∨ b = 4040 ∨ b = 4041 ∨ b = 4042 ∨ b = 4043 ∨ b = 4044 ∨ b = 4045 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4032
  · exact block_4033
  · exact block_4034
  · exact block_4035
  · exact block_4036
  · exact block_4037
  · exact block_4038
  · exact block_4039
  · exact block_4040
  · exact block_4041
  · exact block_4042
  · exact block_4043
  · exact block_4044
  · exact block_4045

end BFAsymptotic.ExactNode.CachedNode22
