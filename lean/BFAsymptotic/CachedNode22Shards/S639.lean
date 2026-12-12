import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8946 : block 8946 = true := by decide +kernel
private theorem block_8947 : block 8947 = true := by decide +kernel
private theorem block_8948 : block 8948 = true := by decide +kernel
private theorem block_8949 : block 8949 = true := by decide +kernel
private theorem block_8950 : block 8950 = true := by decide +kernel
private theorem block_8951 : block 8951 = true := by decide +kernel
private theorem block_8952 : block 8952 = true := by decide +kernel
private theorem block_8953 : block 8953 = true := by decide +kernel
private theorem block_8954 : block 8954 = true := by decide +kernel
private theorem block_8955 : block 8955 = true := by decide +kernel
private theorem block_8956 : block 8956 = true := by decide +kernel
private theorem block_8957 : block 8957 = true := by decide +kernel
private theorem block_8958 : block 8958 = true := by decide +kernel
private theorem block_8959 : block 8959 = true := by decide +kernel

theorem checked_S639 (b : ℕ) (hl : 8946 ≤ b) (hh : b < 8960) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8946 ∨ b = 8947 ∨ b = 8948 ∨ b = 8949 ∨ b = 8950 ∨ b = 8951 ∨ b = 8952 ∨ b = 8953 ∨ b = 8954 ∨ b = 8955 ∨ b = 8956 ∨ b = 8957 ∨ b = 8958 ∨ b = 8959 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8946
  · exact block_8947
  · exact block_8948
  · exact block_8949
  · exact block_8950
  · exact block_8951
  · exact block_8952
  · exact block_8953
  · exact block_8954
  · exact block_8955
  · exact block_8956
  · exact block_8957
  · exact block_8958
  · exact block_8959

end BFAsymptotic.ExactNode.CachedNode22
