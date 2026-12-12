import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6860 : block 6860 = true := by decide +kernel
private theorem block_6861 : block 6861 = true := by decide +kernel
private theorem block_6862 : block 6862 = true := by decide +kernel
private theorem block_6863 : block 6863 = true := by decide +kernel
private theorem block_6864 : block 6864 = true := by decide +kernel
private theorem block_6865 : block 6865 = true := by decide +kernel
private theorem block_6866 : block 6866 = true := by decide +kernel
private theorem block_6867 : block 6867 = true := by decide +kernel
private theorem block_6868 : block 6868 = true := by decide +kernel
private theorem block_6869 : block 6869 = true := by decide +kernel
private theorem block_6870 : block 6870 = true := by decide +kernel
private theorem block_6871 : block 6871 = true := by decide +kernel
private theorem block_6872 : block 6872 = true := by decide +kernel
private theorem block_6873 : block 6873 = true := by decide +kernel

theorem checked_S490 (b : ℕ) (hl : 6860 ≤ b) (hh : b < 6874) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6860 ∨ b = 6861 ∨ b = 6862 ∨ b = 6863 ∨ b = 6864 ∨ b = 6865 ∨ b = 6866 ∨ b = 6867 ∨ b = 6868 ∨ b = 6869 ∨ b = 6870 ∨ b = 6871 ∨ b = 6872 ∨ b = 6873 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6860
  · exact block_6861
  · exact block_6862
  · exact block_6863
  · exact block_6864
  · exact block_6865
  · exact block_6866
  · exact block_6867
  · exact block_6868
  · exact block_6869
  · exact block_6870
  · exact block_6871
  · exact block_6872
  · exact block_6873

end BFAsymptotic.ExactNode.CachedNode22
