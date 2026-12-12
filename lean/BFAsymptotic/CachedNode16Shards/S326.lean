import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2934 : block 2934 = true := by decide +kernel
private theorem block_2935 : block 2935 = true := by decide +kernel
private theorem block_2936 : block 2936 = true := by decide +kernel
private theorem block_2937 : block 2937 = true := by decide +kernel
private theorem block_2938 : block 2938 = true := by decide +kernel
private theorem block_2939 : block 2939 = true := by decide +kernel
private theorem block_2940 : block 2940 = true := by decide +kernel
private theorem block_2941 : block 2941 = true := by decide +kernel
private theorem block_2942 : block 2942 = true := by decide +kernel

theorem checked_S326 (b : ℕ) (hl : 2934 ≤ b) (hh : b < 2943) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2934 ∨ b = 2935 ∨ b = 2936 ∨ b = 2937 ∨ b = 2938 ∨ b = 2939 ∨ b = 2940 ∨ b = 2941 ∨ b = 2942 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2934
  · exact block_2935
  · exact block_2936
  · exact block_2937
  · exact block_2938
  · exact block_2939
  · exact block_2940
  · exact block_2941
  · exact block_2942

end BFAsymptotic.ExactNode.CachedNode16
