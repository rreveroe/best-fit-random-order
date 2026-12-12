import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4844 : block 4844 = true := by decide +kernel
private theorem block_4845 : block 4845 = true := by decide +kernel
private theorem block_4846 : block 4846 = true := by decide +kernel
private theorem block_4847 : block 4847 = true := by decide +kernel
private theorem block_4848 : block 4848 = true := by decide +kernel
private theorem block_4849 : block 4849 = true := by decide +kernel
private theorem block_4850 : block 4850 = true := by decide +kernel
private theorem block_4851 : block 4851 = true := by decide +kernel
private theorem block_4852 : block 4852 = true := by decide +kernel
private theorem block_4853 : block 4853 = true := by decide +kernel
private theorem block_4854 : block 4854 = true := by decide +kernel
private theorem block_4855 : block 4855 = true := by decide +kernel
private theorem block_4856 : block 4856 = true := by decide +kernel
private theorem block_4857 : block 4857 = true := by decide +kernel

theorem checked_S346 (b : ℕ) (hl : 4844 ≤ b) (hh : b < 4858) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4844 ∨ b = 4845 ∨ b = 4846 ∨ b = 4847 ∨ b = 4848 ∨ b = 4849 ∨ b = 4850 ∨ b = 4851 ∨ b = 4852 ∨ b = 4853 ∨ b = 4854 ∨ b = 4855 ∨ b = 4856 ∨ b = 4857 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4844
  · exact block_4845
  · exact block_4846
  · exact block_4847
  · exact block_4848
  · exact block_4849
  · exact block_4850
  · exact block_4851
  · exact block_4852
  · exact block_4853
  · exact block_4854
  · exact block_4855
  · exact block_4856
  · exact block_4857

end BFAsymptotic.ExactNode.CachedNode22
