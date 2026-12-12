import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_960 : block 960 = true := by decide +kernel
private theorem block_961 : block 961 = true := by decide +kernel
private theorem block_962 : block 962 = true := by decide +kernel
private theorem block_963 : block 963 = true := by decide +kernel
private theorem block_964 : block 964 = true := by decide +kernel
private theorem block_965 : block 965 = true := by decide +kernel
private theorem block_966 : block 966 = true := by decide +kernel
private theorem block_967 : block 967 = true := by decide +kernel
private theorem block_968 : block 968 = true := by decide +kernel
private theorem block_969 : block 969 = true := by decide +kernel

theorem checked_S096 (b : ℕ) (hl : 960 ≤ b) (hh : b < 970) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 960 ∨ b = 961 ∨ b = 962 ∨ b = 963 ∨ b = 964 ∨ b = 965 ∨ b = 966 ∨ b = 967 ∨ b = 968 ∨ b = 969 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_960
  · exact block_961
  · exact block_962
  · exact block_963
  · exact block_964
  · exact block_965
  · exact block_966
  · exact block_967
  · exact block_968
  · exact block_969

end BFAsymptotic.ExactNode.CachedNode11
