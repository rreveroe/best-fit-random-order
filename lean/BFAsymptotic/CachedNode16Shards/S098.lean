import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_882 : block 882 = true := by decide +kernel
private theorem block_883 : block 883 = true := by decide +kernel
private theorem block_884 : block 884 = true := by decide +kernel
private theorem block_885 : block 885 = true := by decide +kernel
private theorem block_886 : block 886 = true := by decide +kernel
private theorem block_887 : block 887 = true := by decide +kernel
private theorem block_888 : block 888 = true := by decide +kernel
private theorem block_889 : block 889 = true := by decide +kernel
private theorem block_890 : block 890 = true := by decide +kernel

theorem checked_S098 (b : ℕ) (hl : 882 ≤ b) (hh : b < 891) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 882 ∨ b = 883 ∨ b = 884 ∨ b = 885 ∨ b = 886 ∨ b = 887 ∨ b = 888 ∨ b = 889 ∨ b = 890 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_882
  · exact block_883
  · exact block_884
  · exact block_885
  · exact block_886
  · exact block_887
  · exact block_888
  · exact block_889
  · exact block_890

end BFAsymptotic.ExactNode.CachedNode16
