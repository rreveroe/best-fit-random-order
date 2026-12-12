import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6930 : block 6930 = true := by decide +kernel
private theorem block_6931 : block 6931 = true := by decide +kernel
private theorem block_6932 : block 6932 = true := by decide +kernel
private theorem block_6933 : block 6933 = true := by decide +kernel
private theorem block_6934 : block 6934 = true := by decide +kernel
private theorem block_6935 : block 6935 = true := by decide +kernel
private theorem block_6936 : block 6936 = true := by decide +kernel
private theorem block_6937 : block 6937 = true := by decide +kernel
private theorem block_6938 : block 6938 = true := by decide +kernel
private theorem block_6939 : block 6939 = true := by decide +kernel
private theorem block_6940 : block 6940 = true := by decide +kernel
private theorem block_6941 : block 6941 = true := by decide +kernel
private theorem block_6942 : block 6942 = true := by decide +kernel
private theorem block_6943 : block 6943 = true := by decide +kernel

theorem checked_S495 (b : ℕ) (hl : 6930 ≤ b) (hh : b < 6944) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6930 ∨ b = 6931 ∨ b = 6932 ∨ b = 6933 ∨ b = 6934 ∨ b = 6935 ∨ b = 6936 ∨ b = 6937 ∨ b = 6938 ∨ b = 6939 ∨ b = 6940 ∨ b = 6941 ∨ b = 6942 ∨ b = 6943 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6930
  · exact block_6931
  · exact block_6932
  · exact block_6933
  · exact block_6934
  · exact block_6935
  · exact block_6936
  · exact block_6937
  · exact block_6938
  · exact block_6939
  · exact block_6940
  · exact block_6941
  · exact block_6942
  · exact block_6943

end BFAsymptotic.ExactNode.CachedNode22
