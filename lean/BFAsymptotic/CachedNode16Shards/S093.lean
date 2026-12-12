import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_837 : block 837 = true := by decide +kernel
private theorem block_838 : block 838 = true := by decide +kernel
private theorem block_839 : block 839 = true := by decide +kernel
private theorem block_840 : block 840 = true := by decide +kernel
private theorem block_841 : block 841 = true := by decide +kernel
private theorem block_842 : block 842 = true := by decide +kernel
private theorem block_843 : block 843 = true := by decide +kernel
private theorem block_844 : block 844 = true := by decide +kernel
private theorem block_845 : block 845 = true := by decide +kernel

theorem checked_S093 (b : ℕ) (hl : 837 ≤ b) (hh : b < 846) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 837 ∨ b = 838 ∨ b = 839 ∨ b = 840 ∨ b = 841 ∨ b = 842 ∨ b = 843 ∨ b = 844 ∨ b = 845 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_837
  · exact block_838
  · exact block_839
  · exact block_840
  · exact block_841
  · exact block_842
  · exact block_843
  · exact block_844
  · exact block_845

end BFAsymptotic.ExactNode.CachedNode16
