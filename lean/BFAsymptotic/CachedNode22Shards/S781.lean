import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10934 : block 10934 = true := by decide +kernel
private theorem block_10935 : block 10935 = true := by decide +kernel
private theorem block_10936 : block 10936 = true := by decide +kernel
private theorem block_10937 : block 10937 = true := by decide +kernel
private theorem block_10938 : block 10938 = true := by decide +kernel
private theorem block_10939 : block 10939 = true := by decide +kernel
private theorem block_10940 : block 10940 = true := by decide +kernel
private theorem block_10941 : block 10941 = true := by decide +kernel
private theorem block_10942 : block 10942 = true := by decide +kernel
private theorem block_10943 : block 10943 = true := by decide +kernel
private theorem block_10944 : block 10944 = true := by decide +kernel
private theorem block_10945 : block 10945 = true := by decide +kernel
private theorem block_10946 : block 10946 = true := by decide +kernel
private theorem block_10947 : block 10947 = true := by decide +kernel

theorem checked_S781 (b : ℕ) (hl : 10934 ≤ b) (hh : b < 10948) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10934 ∨ b = 10935 ∨ b = 10936 ∨ b = 10937 ∨ b = 10938 ∨ b = 10939 ∨ b = 10940 ∨ b = 10941 ∨ b = 10942 ∨ b = 10943 ∨ b = 10944 ∨ b = 10945 ∨ b = 10946 ∨ b = 10947 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10934
  · exact block_10935
  · exact block_10936
  · exact block_10937
  · exact block_10938
  · exact block_10939
  · exact block_10940
  · exact block_10941
  · exact block_10942
  · exact block_10943
  · exact block_10944
  · exact block_10945
  · exact block_10946
  · exact block_10947

end BFAsymptotic.ExactNode.CachedNode22
