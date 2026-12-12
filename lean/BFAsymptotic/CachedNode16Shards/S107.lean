import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_963 : block 963 = true := by decide +kernel
private theorem block_964 : block 964 = true := by decide +kernel
private theorem block_965 : block 965 = true := by decide +kernel
private theorem block_966 : block 966 = true := by decide +kernel
private theorem block_967 : block 967 = true := by decide +kernel
private theorem block_968 : block 968 = true := by decide +kernel
private theorem block_969 : block 969 = true := by decide +kernel
private theorem block_970 : block 970 = true := by decide +kernel
private theorem block_971 : block 971 = true := by decide +kernel

theorem checked_S107 (b : ℕ) (hl : 963 ≤ b) (hh : b < 972) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 963 ∨ b = 964 ∨ b = 965 ∨ b = 966 ∨ b = 967 ∨ b = 968 ∨ b = 969 ∨ b = 970 ∨ b = 971 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_963
  · exact block_964
  · exact block_965
  · exact block_966
  · exact block_967
  · exact block_968
  · exact block_969
  · exact block_970
  · exact block_971

end BFAsymptotic.ExactNode.CachedNode16
