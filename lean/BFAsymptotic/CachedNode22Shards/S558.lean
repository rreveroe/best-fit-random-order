import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7812 : block 7812 = true := by decide +kernel
private theorem block_7813 : block 7813 = true := by decide +kernel
private theorem block_7814 : block 7814 = true := by decide +kernel
private theorem block_7815 : block 7815 = true := by decide +kernel
private theorem block_7816 : block 7816 = true := by decide +kernel
private theorem block_7817 : block 7817 = true := by decide +kernel
private theorem block_7818 : block 7818 = true := by decide +kernel
private theorem block_7819 : block 7819 = true := by decide +kernel
private theorem block_7820 : block 7820 = true := by decide +kernel
private theorem block_7821 : block 7821 = true := by decide +kernel
private theorem block_7822 : block 7822 = true := by decide +kernel
private theorem block_7823 : block 7823 = true := by decide +kernel
private theorem block_7824 : block 7824 = true := by decide +kernel
private theorem block_7825 : block 7825 = true := by decide +kernel

theorem checked_S558 (b : ℕ) (hl : 7812 ≤ b) (hh : b < 7826) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7812 ∨ b = 7813 ∨ b = 7814 ∨ b = 7815 ∨ b = 7816 ∨ b = 7817 ∨ b = 7818 ∨ b = 7819 ∨ b = 7820 ∨ b = 7821 ∨ b = 7822 ∨ b = 7823 ∨ b = 7824 ∨ b = 7825 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7812
  · exact block_7813
  · exact block_7814
  · exact block_7815
  · exact block_7816
  · exact block_7817
  · exact block_7818
  · exact block_7819
  · exact block_7820
  · exact block_7821
  · exact block_7822
  · exact block_7823
  · exact block_7824
  · exact block_7825

end BFAsymptotic.ExactNode.CachedNode22
