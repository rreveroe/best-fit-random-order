import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10724 : block 10724 = true := by decide +kernel
private theorem block_10725 : block 10725 = true := by decide +kernel
private theorem block_10726 : block 10726 = true := by decide +kernel
private theorem block_10727 : block 10727 = true := by decide +kernel
private theorem block_10728 : block 10728 = true := by decide +kernel
private theorem block_10729 : block 10729 = true := by decide +kernel
private theorem block_10730 : block 10730 = true := by decide +kernel
private theorem block_10731 : block 10731 = true := by decide +kernel
private theorem block_10732 : block 10732 = true := by decide +kernel
private theorem block_10733 : block 10733 = true := by decide +kernel
private theorem block_10734 : block 10734 = true := by decide +kernel
private theorem block_10735 : block 10735 = true := by decide +kernel
private theorem block_10736 : block 10736 = true := by decide +kernel
private theorem block_10737 : block 10737 = true := by decide +kernel

theorem checked_S766 (b : ℕ) (hl : 10724 ≤ b) (hh : b < 10738) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10724 ∨ b = 10725 ∨ b = 10726 ∨ b = 10727 ∨ b = 10728 ∨ b = 10729 ∨ b = 10730 ∨ b = 10731 ∨ b = 10732 ∨ b = 10733 ∨ b = 10734 ∨ b = 10735 ∨ b = 10736 ∨ b = 10737 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10724
  · exact block_10725
  · exact block_10726
  · exact block_10727
  · exact block_10728
  · exact block_10729
  · exact block_10730
  · exact block_10731
  · exact block_10732
  · exact block_10733
  · exact block_10734
  · exact block_10735
  · exact block_10736
  · exact block_10737

end BFAsymptotic.ExactNode.CachedNode22
