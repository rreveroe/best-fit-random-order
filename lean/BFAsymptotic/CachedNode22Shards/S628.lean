import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8792 : block 8792 = true := by decide +kernel
private theorem block_8793 : block 8793 = true := by decide +kernel
private theorem block_8794 : block 8794 = true := by decide +kernel
private theorem block_8795 : block 8795 = true := by decide +kernel
private theorem block_8796 : block 8796 = true := by decide +kernel
private theorem block_8797 : block 8797 = true := by decide +kernel
private theorem block_8798 : block 8798 = true := by decide +kernel
private theorem block_8799 : block 8799 = true := by decide +kernel
private theorem block_8800 : block 8800 = true := by decide +kernel
private theorem block_8801 : block 8801 = true := by decide +kernel
private theorem block_8802 : block 8802 = true := by decide +kernel
private theorem block_8803 : block 8803 = true := by decide +kernel
private theorem block_8804 : block 8804 = true := by decide +kernel
private theorem block_8805 : block 8805 = true := by decide +kernel

theorem checked_S628 (b : ℕ) (hl : 8792 ≤ b) (hh : b < 8806) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8792 ∨ b = 8793 ∨ b = 8794 ∨ b = 8795 ∨ b = 8796 ∨ b = 8797 ∨ b = 8798 ∨ b = 8799 ∨ b = 8800 ∨ b = 8801 ∨ b = 8802 ∨ b = 8803 ∨ b = 8804 ∨ b = 8805 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8792
  · exact block_8793
  · exact block_8794
  · exact block_8795
  · exact block_8796
  · exact block_8797
  · exact block_8798
  · exact block_8799
  · exact block_8800
  · exact block_8801
  · exact block_8802
  · exact block_8803
  · exact block_8804
  · exact block_8805

end BFAsymptotic.ExactNode.CachedNode22
