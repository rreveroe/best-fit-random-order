import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8862 : block 8862 = true := by decide +kernel
private theorem block_8863 : block 8863 = true := by decide +kernel
private theorem block_8864 : block 8864 = true := by decide +kernel
private theorem block_8865 : block 8865 = true := by decide +kernel
private theorem block_8866 : block 8866 = true := by decide +kernel
private theorem block_8867 : block 8867 = true := by decide +kernel
private theorem block_8868 : block 8868 = true := by decide +kernel
private theorem block_8869 : block 8869 = true := by decide +kernel
private theorem block_8870 : block 8870 = true := by decide +kernel
private theorem block_8871 : block 8871 = true := by decide +kernel
private theorem block_8872 : block 8872 = true := by decide +kernel
private theorem block_8873 : block 8873 = true := by decide +kernel
private theorem block_8874 : block 8874 = true := by decide +kernel
private theorem block_8875 : block 8875 = true := by decide +kernel

theorem checked_S633 (b : ℕ) (hl : 8862 ≤ b) (hh : b < 8876) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8862 ∨ b = 8863 ∨ b = 8864 ∨ b = 8865 ∨ b = 8866 ∨ b = 8867 ∨ b = 8868 ∨ b = 8869 ∨ b = 8870 ∨ b = 8871 ∨ b = 8872 ∨ b = 8873 ∨ b = 8874 ∨ b = 8875 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8862
  · exact block_8863
  · exact block_8864
  · exact block_8865
  · exact block_8866
  · exact block_8867
  · exact block_8868
  · exact block_8869
  · exact block_8870
  · exact block_8871
  · exact block_8872
  · exact block_8873
  · exact block_8874
  · exact block_8875

end BFAsymptotic.ExactNode.CachedNode22
