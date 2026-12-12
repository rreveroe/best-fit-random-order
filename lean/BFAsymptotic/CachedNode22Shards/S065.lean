import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_910 : block 910 = true := by decide +kernel
private theorem block_911 : block 911 = true := by decide +kernel
private theorem block_912 : block 912 = true := by decide +kernel
private theorem block_913 : block 913 = true := by decide +kernel
private theorem block_914 : block 914 = true := by decide +kernel
private theorem block_915 : block 915 = true := by decide +kernel
private theorem block_916 : block 916 = true := by decide +kernel
private theorem block_917 : block 917 = true := by decide +kernel
private theorem block_918 : block 918 = true := by decide +kernel
private theorem block_919 : block 919 = true := by decide +kernel
private theorem block_920 : block 920 = true := by decide +kernel
private theorem block_921 : block 921 = true := by decide +kernel
private theorem block_922 : block 922 = true := by decide +kernel
private theorem block_923 : block 923 = true := by decide +kernel

theorem checked_S065 (b : ℕ) (hl : 910 ≤ b) (hh : b < 924) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 910 ∨ b = 911 ∨ b = 912 ∨ b = 913 ∨ b = 914 ∨ b = 915 ∨ b = 916 ∨ b = 917 ∨ b = 918 ∨ b = 919 ∨ b = 920 ∨ b = 921 ∨ b = 922 ∨ b = 923 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_910
  · exact block_911
  · exact block_912
  · exact block_913
  · exact block_914
  · exact block_915
  · exact block_916
  · exact block_917
  · exact block_918
  · exact block_919
  · exact block_920
  · exact block_921
  · exact block_922
  · exact block_923

end BFAsymptotic.ExactNode.CachedNode22
