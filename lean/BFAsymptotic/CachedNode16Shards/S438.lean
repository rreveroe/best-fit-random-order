import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3942 : block 3942 = true := by decide +kernel
private theorem block_3943 : block 3943 = true := by decide +kernel
private theorem block_3944 : block 3944 = true := by decide +kernel
private theorem block_3945 : block 3945 = true := by decide +kernel
private theorem block_3946 : block 3946 = true := by decide +kernel
private theorem block_3947 : block 3947 = true := by decide +kernel
private theorem block_3948 : block 3948 = true := by decide +kernel
private theorem block_3949 : block 3949 = true := by decide +kernel
private theorem block_3950 : block 3950 = true := by decide +kernel

theorem checked_S438 (b : ℕ) (hl : 3942 ≤ b) (hh : b < 3951) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3942 ∨ b = 3943 ∨ b = 3944 ∨ b = 3945 ∨ b = 3946 ∨ b = 3947 ∨ b = 3948 ∨ b = 3949 ∨ b = 3950 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3942
  · exact block_3943
  · exact block_3944
  · exact block_3945
  · exact block_3946
  · exact block_3947
  · exact block_3948
  · exact block_3949
  · exact block_3950

end BFAsymptotic.ExactNode.CachedNode16
