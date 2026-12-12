import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_952 : block 952 = true := by decide +kernel
private theorem block_953 : block 953 = true := by decide +kernel
private theorem block_954 : block 954 = true := by decide +kernel
private theorem block_955 : block 955 = true := by decide +kernel
private theorem block_956 : block 956 = true := by decide +kernel
private theorem block_957 : block 957 = true := by decide +kernel
private theorem block_958 : block 958 = true := by decide +kernel
private theorem block_959 : block 959 = true := by decide +kernel
private theorem block_960 : block 960 = true := by decide +kernel
private theorem block_961 : block 961 = true := by decide +kernel
private theorem block_962 : block 962 = true := by decide +kernel
private theorem block_963 : block 963 = true := by decide +kernel
private theorem block_964 : block 964 = true := by decide +kernel
private theorem block_965 : block 965 = true := by decide +kernel

theorem checked_S068 (b : ℕ) (hl : 952 ≤ b) (hh : b < 966) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 952 ∨ b = 953 ∨ b = 954 ∨ b = 955 ∨ b = 956 ∨ b = 957 ∨ b = 958 ∨ b = 959 ∨ b = 960 ∨ b = 961 ∨ b = 962 ∨ b = 963 ∨ b = 964 ∨ b = 965 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_952
  · exact block_953
  · exact block_954
  · exact block_955
  · exact block_956
  · exact block_957
  · exact block_958
  · exact block_959
  · exact block_960
  · exact block_961
  · exact block_962
  · exact block_963
  · exact block_964
  · exact block_965

end BFAsymptotic.ExactNode.CachedNode22
