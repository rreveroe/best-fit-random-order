import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1980 : block 1980 = true := by decide +kernel
private theorem block_1981 : block 1981 = true := by decide +kernel
private theorem block_1982 : block 1982 = true := by decide +kernel
private theorem block_1983 : block 1983 = true := by decide +kernel
private theorem block_1984 : block 1984 = true := by decide +kernel
private theorem block_1985 : block 1985 = true := by decide +kernel
private theorem block_1986 : block 1986 = true := by decide +kernel
private theorem block_1987 : block 1987 = true := by decide +kernel
private theorem block_1988 : block 1988 = true := by decide +kernel

theorem checked_S220 (b : ℕ) (hl : 1980 ≤ b) (hh : b < 1989) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1980 ∨ b = 1981 ∨ b = 1982 ∨ b = 1983 ∨ b = 1984 ∨ b = 1985 ∨ b = 1986 ∨ b = 1987 ∨ b = 1988 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1980
  · exact block_1981
  · exact block_1982
  · exact block_1983
  · exact block_1984
  · exact block_1985
  · exact block_1986
  · exact block_1987
  · exact block_1988

end BFAsymptotic.ExactNode.CachedNode16
