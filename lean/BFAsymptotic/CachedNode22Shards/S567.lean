import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7938 : block 7938 = true := by decide +kernel
private theorem block_7939 : block 7939 = true := by decide +kernel
private theorem block_7940 : block 7940 = true := by decide +kernel
private theorem block_7941 : block 7941 = true := by decide +kernel
private theorem block_7942 : block 7942 = true := by decide +kernel
private theorem block_7943 : block 7943 = true := by decide +kernel
private theorem block_7944 : block 7944 = true := by decide +kernel
private theorem block_7945 : block 7945 = true := by decide +kernel
private theorem block_7946 : block 7946 = true := by decide +kernel
private theorem block_7947 : block 7947 = true := by decide +kernel
private theorem block_7948 : block 7948 = true := by decide +kernel
private theorem block_7949 : block 7949 = true := by decide +kernel
private theorem block_7950 : block 7950 = true := by decide +kernel
private theorem block_7951 : block 7951 = true := by decide +kernel

theorem checked_S567 (b : ℕ) (hl : 7938 ≤ b) (hh : b < 7952) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7938 ∨ b = 7939 ∨ b = 7940 ∨ b = 7941 ∨ b = 7942 ∨ b = 7943 ∨ b = 7944 ∨ b = 7945 ∨ b = 7946 ∨ b = 7947 ∨ b = 7948 ∨ b = 7949 ∨ b = 7950 ∨ b = 7951 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7938
  · exact block_7939
  · exact block_7940
  · exact block_7941
  · exact block_7942
  · exact block_7943
  · exact block_7944
  · exact block_7945
  · exact block_7946
  · exact block_7947
  · exact block_7948
  · exact block_7949
  · exact block_7950
  · exact block_7951

end BFAsymptotic.ExactNode.CachedNode22
