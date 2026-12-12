import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10878 : block 10878 = true := by decide +kernel
private theorem block_10879 : block 10879 = true := by decide +kernel
private theorem block_10880 : block 10880 = true := by decide +kernel
private theorem block_10881 : block 10881 = true := by decide +kernel
private theorem block_10882 : block 10882 = true := by decide +kernel
private theorem block_10883 : block 10883 = true := by decide +kernel
private theorem block_10884 : block 10884 = true := by decide +kernel
private theorem block_10885 : block 10885 = true := by decide +kernel
private theorem block_10886 : block 10886 = true := by decide +kernel
private theorem block_10887 : block 10887 = true := by decide +kernel
private theorem block_10888 : block 10888 = true := by decide +kernel
private theorem block_10889 : block 10889 = true := by decide +kernel
private theorem block_10890 : block 10890 = true := by decide +kernel
private theorem block_10891 : block 10891 = true := by decide +kernel

theorem checked_S777 (b : ℕ) (hl : 10878 ≤ b) (hh : b < 10892) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10878 ∨ b = 10879 ∨ b = 10880 ∨ b = 10881 ∨ b = 10882 ∨ b = 10883 ∨ b = 10884 ∨ b = 10885 ∨ b = 10886 ∨ b = 10887 ∨ b = 10888 ∨ b = 10889 ∨ b = 10890 ∨ b = 10891 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10878
  · exact block_10879
  · exact block_10880
  · exact block_10881
  · exact block_10882
  · exact block_10883
  · exact block_10884
  · exact block_10885
  · exact block_10886
  · exact block_10887
  · exact block_10888
  · exact block_10889
  · exact block_10890
  · exact block_10891

end BFAsymptotic.ExactNode.CachedNode22
