import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6944 : block 6944 = true := by decide +kernel
private theorem block_6945 : block 6945 = true := by decide +kernel
private theorem block_6946 : block 6946 = true := by decide +kernel
private theorem block_6947 : block 6947 = true := by decide +kernel
private theorem block_6948 : block 6948 = true := by decide +kernel
private theorem block_6949 : block 6949 = true := by decide +kernel
private theorem block_6950 : block 6950 = true := by decide +kernel
private theorem block_6951 : block 6951 = true := by decide +kernel
private theorem block_6952 : block 6952 = true := by decide +kernel
private theorem block_6953 : block 6953 = true := by decide +kernel
private theorem block_6954 : block 6954 = true := by decide +kernel
private theorem block_6955 : block 6955 = true := by decide +kernel
private theorem block_6956 : block 6956 = true := by decide +kernel
private theorem block_6957 : block 6957 = true := by decide +kernel

theorem checked_S496 (b : ℕ) (hl : 6944 ≤ b) (hh : b < 6958) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6944 ∨ b = 6945 ∨ b = 6946 ∨ b = 6947 ∨ b = 6948 ∨ b = 6949 ∨ b = 6950 ∨ b = 6951 ∨ b = 6952 ∨ b = 6953 ∨ b = 6954 ∨ b = 6955 ∨ b = 6956 ∨ b = 6957 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6944
  · exact block_6945
  · exact block_6946
  · exact block_6947
  · exact block_6948
  · exact block_6949
  · exact block_6950
  · exact block_6951
  · exact block_6952
  · exact block_6953
  · exact block_6954
  · exact block_6955
  · exact block_6956
  · exact block_6957

end BFAsymptotic.ExactNode.CachedNode22
