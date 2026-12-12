import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3933 : block 3933 = true := by decide +kernel
private theorem block_3934 : block 3934 = true := by decide +kernel
private theorem block_3935 : block 3935 = true := by decide +kernel
private theorem block_3936 : block 3936 = true := by decide +kernel
private theorem block_3937 : block 3937 = true := by decide +kernel
private theorem block_3938 : block 3938 = true := by decide +kernel
private theorem block_3939 : block 3939 = true := by decide +kernel
private theorem block_3940 : block 3940 = true := by decide +kernel
private theorem block_3941 : block 3941 = true := by decide +kernel

theorem checked_S437 (b : ℕ) (hl : 3933 ≤ b) (hh : b < 3942) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3933 ∨ b = 3934 ∨ b = 3935 ∨ b = 3936 ∨ b = 3937 ∨ b = 3938 ∨ b = 3939 ∨ b = 3940 ∨ b = 3941 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3933
  · exact block_3934
  · exact block_3935
  · exact block_3936
  · exact block_3937
  · exact block_3938
  · exact block_3939
  · exact block_3940
  · exact block_3941

end BFAsymptotic.ExactNode.CachedNode16
