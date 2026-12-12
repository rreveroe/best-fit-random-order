import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_966 : block 966 = true := by decide +kernel
private theorem block_967 : block 967 = true := by decide +kernel
private theorem block_968 : block 968 = true := by decide +kernel
private theorem block_969 : block 969 = true := by decide +kernel
private theorem block_970 : block 970 = true := by decide +kernel
private theorem block_971 : block 971 = true := by decide +kernel
private theorem block_972 : block 972 = true := by decide +kernel
private theorem block_973 : block 973 = true := by decide +kernel
private theorem block_974 : block 974 = true := by decide +kernel
private theorem block_975 : block 975 = true := by decide +kernel
private theorem block_976 : block 976 = true := by decide +kernel
private theorem block_977 : block 977 = true := by decide +kernel
private theorem block_978 : block 978 = true := by decide +kernel
private theorem block_979 : block 979 = true := by decide +kernel

theorem checked_S069 (b : ℕ) (hl : 966 ≤ b) (hh : b < 980) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 966 ∨ b = 967 ∨ b = 968 ∨ b = 969 ∨ b = 970 ∨ b = 971 ∨ b = 972 ∨ b = 973 ∨ b = 974 ∨ b = 975 ∨ b = 976 ∨ b = 977 ∨ b = 978 ∨ b = 979 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_966
  · exact block_967
  · exact block_968
  · exact block_969
  · exact block_970
  · exact block_971
  · exact block_972
  · exact block_973
  · exact block_974
  · exact block_975
  · exact block_976
  · exact block_977
  · exact block_978
  · exact block_979

end BFAsymptotic.ExactNode.CachedNode22
