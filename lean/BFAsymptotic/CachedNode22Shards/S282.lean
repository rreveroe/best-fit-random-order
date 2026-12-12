import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3948 : block 3948 = true := by decide +kernel
private theorem block_3949 : block 3949 = true := by decide +kernel
private theorem block_3950 : block 3950 = true := by decide +kernel
private theorem block_3951 : block 3951 = true := by decide +kernel
private theorem block_3952 : block 3952 = true := by decide +kernel
private theorem block_3953 : block 3953 = true := by decide +kernel
private theorem block_3954 : block 3954 = true := by decide +kernel
private theorem block_3955 : block 3955 = true := by decide +kernel
private theorem block_3956 : block 3956 = true := by decide +kernel
private theorem block_3957 : block 3957 = true := by decide +kernel
private theorem block_3958 : block 3958 = true := by decide +kernel
private theorem block_3959 : block 3959 = true := by decide +kernel
private theorem block_3960 : block 3960 = true := by decide +kernel
private theorem block_3961 : block 3961 = true := by decide +kernel

theorem checked_S282 (b : ℕ) (hl : 3948 ≤ b) (hh : b < 3962) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3948 ∨ b = 3949 ∨ b = 3950 ∨ b = 3951 ∨ b = 3952 ∨ b = 3953 ∨ b = 3954 ∨ b = 3955 ∨ b = 3956 ∨ b = 3957 ∨ b = 3958 ∨ b = 3959 ∨ b = 3960 ∨ b = 3961 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3948
  · exact block_3949
  · exact block_3950
  · exact block_3951
  · exact block_3952
  · exact block_3953
  · exact block_3954
  · exact block_3955
  · exact block_3956
  · exact block_3957
  · exact block_3958
  · exact block_3959
  · exact block_3960
  · exact block_3961

end BFAsymptotic.ExactNode.CachedNode22
