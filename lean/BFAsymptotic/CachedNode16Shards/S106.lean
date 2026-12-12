import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_954 : block 954 = true := by decide +kernel
private theorem block_955 : block 955 = true := by decide +kernel
private theorem block_956 : block 956 = true := by decide +kernel
private theorem block_957 : block 957 = true := by decide +kernel
private theorem block_958 : block 958 = true := by decide +kernel
private theorem block_959 : block 959 = true := by decide +kernel
private theorem block_960 : block 960 = true := by decide +kernel
private theorem block_961 : block 961 = true := by decide +kernel
private theorem block_962 : block 962 = true := by decide +kernel

theorem checked_S106 (b : ℕ) (hl : 954 ≤ b) (hh : b < 963) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 954 ∨ b = 955 ∨ b = 956 ∨ b = 957 ∨ b = 958 ∨ b = 959 ∨ b = 960 ∨ b = 961 ∨ b = 962 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_954
  · exact block_955
  · exact block_956
  · exact block_957
  · exact block_958
  · exact block_959
  · exact block_960
  · exact block_961
  · exact block_962

end BFAsymptotic.ExactNode.CachedNode16
