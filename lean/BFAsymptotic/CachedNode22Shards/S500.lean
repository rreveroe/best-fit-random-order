import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7000 : block 7000 = true := by decide +kernel
private theorem block_7001 : block 7001 = true := by decide +kernel
private theorem block_7002 : block 7002 = true := by decide +kernel
private theorem block_7003 : block 7003 = true := by decide +kernel
private theorem block_7004 : block 7004 = true := by decide +kernel
private theorem block_7005 : block 7005 = true := by decide +kernel
private theorem block_7006 : block 7006 = true := by decide +kernel
private theorem block_7007 : block 7007 = true := by decide +kernel
private theorem block_7008 : block 7008 = true := by decide +kernel
private theorem block_7009 : block 7009 = true := by decide +kernel
private theorem block_7010 : block 7010 = true := by decide +kernel
private theorem block_7011 : block 7011 = true := by decide +kernel
private theorem block_7012 : block 7012 = true := by decide +kernel
private theorem block_7013 : block 7013 = true := by decide +kernel

theorem checked_S500 (b : ℕ) (hl : 7000 ≤ b) (hh : b < 7014) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7000 ∨ b = 7001 ∨ b = 7002 ∨ b = 7003 ∨ b = 7004 ∨ b = 7005 ∨ b = 7006 ∨ b = 7007 ∨ b = 7008 ∨ b = 7009 ∨ b = 7010 ∨ b = 7011 ∨ b = 7012 ∨ b = 7013 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7000
  · exact block_7001
  · exact block_7002
  · exact block_7003
  · exact block_7004
  · exact block_7005
  · exact block_7006
  · exact block_7007
  · exact block_7008
  · exact block_7009
  · exact block_7010
  · exact block_7011
  · exact block_7012
  · exact block_7013

end BFAsymptotic.ExactNode.CachedNode22
