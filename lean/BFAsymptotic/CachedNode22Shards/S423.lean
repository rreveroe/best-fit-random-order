import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5922 : block 5922 = true := by decide +kernel
private theorem block_5923 : block 5923 = true := by decide +kernel
private theorem block_5924 : block 5924 = true := by decide +kernel
private theorem block_5925 : block 5925 = true := by decide +kernel
private theorem block_5926 : block 5926 = true := by decide +kernel
private theorem block_5927 : block 5927 = true := by decide +kernel
private theorem block_5928 : block 5928 = true := by decide +kernel
private theorem block_5929 : block 5929 = true := by decide +kernel
private theorem block_5930 : block 5930 = true := by decide +kernel
private theorem block_5931 : block 5931 = true := by decide +kernel
private theorem block_5932 : block 5932 = true := by decide +kernel
private theorem block_5933 : block 5933 = true := by decide +kernel
private theorem block_5934 : block 5934 = true := by decide +kernel
private theorem block_5935 : block 5935 = true := by decide +kernel

theorem checked_S423 (b : ℕ) (hl : 5922 ≤ b) (hh : b < 5936) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5922 ∨ b = 5923 ∨ b = 5924 ∨ b = 5925 ∨ b = 5926 ∨ b = 5927 ∨ b = 5928 ∨ b = 5929 ∨ b = 5930 ∨ b = 5931 ∨ b = 5932 ∨ b = 5933 ∨ b = 5934 ∨ b = 5935 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5922
  · exact block_5923
  · exact block_5924
  · exact block_5925
  · exact block_5926
  · exact block_5927
  · exact block_5928
  · exact block_5929
  · exact block_5930
  · exact block_5931
  · exact block_5932
  · exact block_5933
  · exact block_5934
  · exact block_5935

end BFAsymptotic.ExactNode.CachedNode22
