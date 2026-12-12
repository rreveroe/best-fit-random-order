import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6972 : block 6972 = true := by decide +kernel
private theorem block_6973 : block 6973 = true := by decide +kernel
private theorem block_6974 : block 6974 = true := by decide +kernel
private theorem block_6975 : block 6975 = true := by decide +kernel
private theorem block_6976 : block 6976 = true := by decide +kernel
private theorem block_6977 : block 6977 = true := by decide +kernel
private theorem block_6978 : block 6978 = true := by decide +kernel
private theorem block_6979 : block 6979 = true := by decide +kernel
private theorem block_6980 : block 6980 = true := by decide +kernel
private theorem block_6981 : block 6981 = true := by decide +kernel
private theorem block_6982 : block 6982 = true := by decide +kernel
private theorem block_6983 : block 6983 = true := by decide +kernel
private theorem block_6984 : block 6984 = true := by decide +kernel
private theorem block_6985 : block 6985 = true := by decide +kernel

theorem checked_S498 (b : ℕ) (hl : 6972 ≤ b) (hh : b < 6986) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6972 ∨ b = 6973 ∨ b = 6974 ∨ b = 6975 ∨ b = 6976 ∨ b = 6977 ∨ b = 6978 ∨ b = 6979 ∨ b = 6980 ∨ b = 6981 ∨ b = 6982 ∨ b = 6983 ∨ b = 6984 ∨ b = 6985 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6972
  · exact block_6973
  · exact block_6974
  · exact block_6975
  · exact block_6976
  · exact block_6977
  · exact block_6978
  · exact block_6979
  · exact block_6980
  · exact block_6981
  · exact block_6982
  · exact block_6983
  · exact block_6984
  · exact block_6985

end BFAsymptotic.ExactNode.CachedNode22
