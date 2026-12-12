import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10808 : block 10808 = true := by decide +kernel
private theorem block_10809 : block 10809 = true := by decide +kernel
private theorem block_10810 : block 10810 = true := by decide +kernel
private theorem block_10811 : block 10811 = true := by decide +kernel
private theorem block_10812 : block 10812 = true := by decide +kernel
private theorem block_10813 : block 10813 = true := by decide +kernel
private theorem block_10814 : block 10814 = true := by decide +kernel
private theorem block_10815 : block 10815 = true := by decide +kernel
private theorem block_10816 : block 10816 = true := by decide +kernel
private theorem block_10817 : block 10817 = true := by decide +kernel
private theorem block_10818 : block 10818 = true := by decide +kernel
private theorem block_10819 : block 10819 = true := by decide +kernel
private theorem block_10820 : block 10820 = true := by decide +kernel
private theorem block_10821 : block 10821 = true := by decide +kernel

theorem checked_S772 (b : ℕ) (hl : 10808 ≤ b) (hh : b < 10822) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10808 ∨ b = 10809 ∨ b = 10810 ∨ b = 10811 ∨ b = 10812 ∨ b = 10813 ∨ b = 10814 ∨ b = 10815 ∨ b = 10816 ∨ b = 10817 ∨ b = 10818 ∨ b = 10819 ∨ b = 10820 ∨ b = 10821 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10808
  · exact block_10809
  · exact block_10810
  · exact block_10811
  · exact block_10812
  · exact block_10813
  · exact block_10814
  · exact block_10815
  · exact block_10816
  · exact block_10817
  · exact block_10818
  · exact block_10819
  · exact block_10820
  · exact block_10821

end BFAsymptotic.ExactNode.CachedNode22
