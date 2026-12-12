import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4942 : block 4942 = true := by decide +kernel
private theorem block_4943 : block 4943 = true := by decide +kernel
private theorem block_4944 : block 4944 = true := by decide +kernel
private theorem block_4945 : block 4945 = true := by decide +kernel
private theorem block_4946 : block 4946 = true := by decide +kernel
private theorem block_4947 : block 4947 = true := by decide +kernel
private theorem block_4948 : block 4948 = true := by decide +kernel
private theorem block_4949 : block 4949 = true := by decide +kernel
private theorem block_4950 : block 4950 = true := by decide +kernel
private theorem block_4951 : block 4951 = true := by decide +kernel
private theorem block_4952 : block 4952 = true := by decide +kernel
private theorem block_4953 : block 4953 = true := by decide +kernel
private theorem block_4954 : block 4954 = true := by decide +kernel
private theorem block_4955 : block 4955 = true := by decide +kernel

theorem checked_S353 (b : ℕ) (hl : 4942 ≤ b) (hh : b < 4956) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4942 ∨ b = 4943 ∨ b = 4944 ∨ b = 4945 ∨ b = 4946 ∨ b = 4947 ∨ b = 4948 ∨ b = 4949 ∨ b = 4950 ∨ b = 4951 ∨ b = 4952 ∨ b = 4953 ∨ b = 4954 ∨ b = 4955 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4942
  · exact block_4943
  · exact block_4944
  · exact block_4945
  · exact block_4946
  · exact block_4947
  · exact block_4948
  · exact block_4949
  · exact block_4950
  · exact block_4951
  · exact block_4952
  · exact block_4953
  · exact block_4954
  · exact block_4955

end BFAsymptotic.ExactNode.CachedNode22
