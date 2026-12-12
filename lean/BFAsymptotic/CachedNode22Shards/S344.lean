import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4816 : block 4816 = true := by decide +kernel
private theorem block_4817 : block 4817 = true := by decide +kernel
private theorem block_4818 : block 4818 = true := by decide +kernel
private theorem block_4819 : block 4819 = true := by decide +kernel
private theorem block_4820 : block 4820 = true := by decide +kernel
private theorem block_4821 : block 4821 = true := by decide +kernel
private theorem block_4822 : block 4822 = true := by decide +kernel
private theorem block_4823 : block 4823 = true := by decide +kernel
private theorem block_4824 : block 4824 = true := by decide +kernel
private theorem block_4825 : block 4825 = true := by decide +kernel
private theorem block_4826 : block 4826 = true := by decide +kernel
private theorem block_4827 : block 4827 = true := by decide +kernel
private theorem block_4828 : block 4828 = true := by decide +kernel
private theorem block_4829 : block 4829 = true := by decide +kernel

theorem checked_S344 (b : ℕ) (hl : 4816 ≤ b) (hh : b < 4830) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4816 ∨ b = 4817 ∨ b = 4818 ∨ b = 4819 ∨ b = 4820 ∨ b = 4821 ∨ b = 4822 ∨ b = 4823 ∨ b = 4824 ∨ b = 4825 ∨ b = 4826 ∨ b = 4827 ∨ b = 4828 ∨ b = 4829 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4816
  · exact block_4817
  · exact block_4818
  · exact block_4819
  · exact block_4820
  · exact block_4821
  · exact block_4822
  · exact block_4823
  · exact block_4824
  · exact block_4825
  · exact block_4826
  · exact block_4827
  · exact block_4828
  · exact block_4829

end BFAsymptotic.ExactNode.CachedNode22
