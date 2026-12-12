import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3934 : block 3934 = true := by decide +kernel
private theorem block_3935 : block 3935 = true := by decide +kernel
private theorem block_3936 : block 3936 = true := by decide +kernel
private theorem block_3937 : block 3937 = true := by decide +kernel
private theorem block_3938 : block 3938 = true := by decide +kernel
private theorem block_3939 : block 3939 = true := by decide +kernel
private theorem block_3940 : block 3940 = true := by decide +kernel
private theorem block_3941 : block 3941 = true := by decide +kernel
private theorem block_3942 : block 3942 = true := by decide +kernel
private theorem block_3943 : block 3943 = true := by decide +kernel
private theorem block_3944 : block 3944 = true := by decide +kernel
private theorem block_3945 : block 3945 = true := by decide +kernel
private theorem block_3946 : block 3946 = true := by decide +kernel
private theorem block_3947 : block 3947 = true := by decide +kernel

theorem checked_S281 (b : ℕ) (hl : 3934 ≤ b) (hh : b < 3948) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3934 ∨ b = 3935 ∨ b = 3936 ∨ b = 3937 ∨ b = 3938 ∨ b = 3939 ∨ b = 3940 ∨ b = 3941 ∨ b = 3942 ∨ b = 3943 ∨ b = 3944 ∨ b = 3945 ∨ b = 3946 ∨ b = 3947 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3934
  · exact block_3935
  · exact block_3936
  · exact block_3937
  · exact block_3938
  · exact block_3939
  · exact block_3940
  · exact block_3941
  · exact block_3942
  · exact block_3943
  · exact block_3944
  · exact block_3945
  · exact block_3946
  · exact block_3947

end BFAsymptotic.ExactNode.CachedNode22
