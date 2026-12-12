import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3976 : block 3976 = true := by decide +kernel
private theorem block_3977 : block 3977 = true := by decide +kernel
private theorem block_3978 : block 3978 = true := by decide +kernel
private theorem block_3979 : block 3979 = true := by decide +kernel
private theorem block_3980 : block 3980 = true := by decide +kernel
private theorem block_3981 : block 3981 = true := by decide +kernel
private theorem block_3982 : block 3982 = true := by decide +kernel
private theorem block_3983 : block 3983 = true := by decide +kernel
private theorem block_3984 : block 3984 = true := by decide +kernel
private theorem block_3985 : block 3985 = true := by decide +kernel
private theorem block_3986 : block 3986 = true := by decide +kernel
private theorem block_3987 : block 3987 = true := by decide +kernel
private theorem block_3988 : block 3988 = true := by decide +kernel
private theorem block_3989 : block 3989 = true := by decide +kernel

theorem checked_S284 (b : ℕ) (hl : 3976 ≤ b) (hh : b < 3990) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3976 ∨ b = 3977 ∨ b = 3978 ∨ b = 3979 ∨ b = 3980 ∨ b = 3981 ∨ b = 3982 ∨ b = 3983 ∨ b = 3984 ∨ b = 3985 ∨ b = 3986 ∨ b = 3987 ∨ b = 3988 ∨ b = 3989 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3976
  · exact block_3977
  · exact block_3978
  · exact block_3979
  · exact block_3980
  · exact block_3981
  · exact block_3982
  · exact block_3983
  · exact block_3984
  · exact block_3985
  · exact block_3986
  · exact block_3987
  · exact block_3988
  · exact block_3989

end BFAsymptotic.ExactNode.CachedNode22
