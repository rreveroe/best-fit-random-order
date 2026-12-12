import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10682 : block 10682 = true := by decide +kernel
private theorem block_10683 : block 10683 = true := by decide +kernel
private theorem block_10684 : block 10684 = true := by decide +kernel
private theorem block_10685 : block 10685 = true := by decide +kernel
private theorem block_10686 : block 10686 = true := by decide +kernel
private theorem block_10687 : block 10687 = true := by decide +kernel
private theorem block_10688 : block 10688 = true := by decide +kernel
private theorem block_10689 : block 10689 = true := by decide +kernel
private theorem block_10690 : block 10690 = true := by decide +kernel
private theorem block_10691 : block 10691 = true := by decide +kernel
private theorem block_10692 : block 10692 = true := by decide +kernel
private theorem block_10693 : block 10693 = true := by decide +kernel
private theorem block_10694 : block 10694 = true := by decide +kernel
private theorem block_10695 : block 10695 = true := by decide +kernel

theorem checked_S763 (b : ℕ) (hl : 10682 ≤ b) (hh : b < 10696) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10682 ∨ b = 10683 ∨ b = 10684 ∨ b = 10685 ∨ b = 10686 ∨ b = 10687 ∨ b = 10688 ∨ b = 10689 ∨ b = 10690 ∨ b = 10691 ∨ b = 10692 ∨ b = 10693 ∨ b = 10694 ∨ b = 10695 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10682
  · exact block_10683
  · exact block_10684
  · exact block_10685
  · exact block_10686
  · exact block_10687
  · exact block_10688
  · exact block_10689
  · exact block_10690
  · exact block_10691
  · exact block_10692
  · exact block_10693
  · exact block_10694
  · exact block_10695

end BFAsymptotic.ExactNode.CachedNode22
