import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7994 : block 7994 = true := by decide +kernel
private theorem block_7995 : block 7995 = true := by decide +kernel
private theorem block_7996 : block 7996 = true := by decide +kernel
private theorem block_7997 : block 7997 = true := by decide +kernel
private theorem block_7998 : block 7998 = true := by decide +kernel
private theorem block_7999 : block 7999 = true := by decide +kernel
private theorem block_8000 : block 8000 = true := by decide +kernel
private theorem block_8001 : block 8001 = true := by decide +kernel
private theorem block_8002 : block 8002 = true := by decide +kernel
private theorem block_8003 : block 8003 = true := by decide +kernel
private theorem block_8004 : block 8004 = true := by decide +kernel
private theorem block_8005 : block 8005 = true := by decide +kernel
private theorem block_8006 : block 8006 = true := by decide +kernel
private theorem block_8007 : block 8007 = true := by decide +kernel

theorem checked_S571 (b : ℕ) (hl : 7994 ≤ b) (hh : b < 8008) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7994 ∨ b = 7995 ∨ b = 7996 ∨ b = 7997 ∨ b = 7998 ∨ b = 7999 ∨ b = 8000 ∨ b = 8001 ∨ b = 8002 ∨ b = 8003 ∨ b = 8004 ∨ b = 8005 ∨ b = 8006 ∨ b = 8007 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7994
  · exact block_7995
  · exact block_7996
  · exact block_7997
  · exact block_7998
  · exact block_7999
  · exact block_8000
  · exact block_8001
  · exact block_8002
  · exact block_8003
  · exact block_8004
  · exact block_8005
  · exact block_8006
  · exact block_8007

end BFAsymptotic.ExactNode.CachedNode22
