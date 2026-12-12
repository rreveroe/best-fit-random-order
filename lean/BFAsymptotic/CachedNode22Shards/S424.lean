import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5936 : block 5936 = true := by decide +kernel
private theorem block_5937 : block 5937 = true := by decide +kernel
private theorem block_5938 : block 5938 = true := by decide +kernel
private theorem block_5939 : block 5939 = true := by decide +kernel
private theorem block_5940 : block 5940 = true := by decide +kernel
private theorem block_5941 : block 5941 = true := by decide +kernel
private theorem block_5942 : block 5942 = true := by decide +kernel
private theorem block_5943 : block 5943 = true := by decide +kernel
private theorem block_5944 : block 5944 = true := by decide +kernel
private theorem block_5945 : block 5945 = true := by decide +kernel
private theorem block_5946 : block 5946 = true := by decide +kernel
private theorem block_5947 : block 5947 = true := by decide +kernel
private theorem block_5948 : block 5948 = true := by decide +kernel
private theorem block_5949 : block 5949 = true := by decide +kernel

theorem checked_S424 (b : ℕ) (hl : 5936 ≤ b) (hh : b < 5950) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5936 ∨ b = 5937 ∨ b = 5938 ∨ b = 5939 ∨ b = 5940 ∨ b = 5941 ∨ b = 5942 ∨ b = 5943 ∨ b = 5944 ∨ b = 5945 ∨ b = 5946 ∨ b = 5947 ∨ b = 5948 ∨ b = 5949 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5936
  · exact block_5937
  · exact block_5938
  · exact block_5939
  · exact block_5940
  · exact block_5941
  · exact block_5942
  · exact block_5943
  · exact block_5944
  · exact block_5945
  · exact block_5946
  · exact block_5947
  · exact block_5948
  · exact block_5949

end BFAsymptotic.ExactNode.CachedNode22
