import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7084 : block 7084 = true := by decide +kernel
private theorem block_7085 : block 7085 = true := by decide +kernel
private theorem block_7086 : block 7086 = true := by decide +kernel
private theorem block_7087 : block 7087 = true := by decide +kernel
private theorem block_7088 : block 7088 = true := by decide +kernel
private theorem block_7089 : block 7089 = true := by decide +kernel
private theorem block_7090 : block 7090 = true := by decide +kernel
private theorem block_7091 : block 7091 = true := by decide +kernel
private theorem block_7092 : block 7092 = true := by decide +kernel
private theorem block_7093 : block 7093 = true := by decide +kernel
private theorem block_7094 : block 7094 = true := by decide +kernel
private theorem block_7095 : block 7095 = true := by decide +kernel
private theorem block_7096 : block 7096 = true := by decide +kernel
private theorem block_7097 : block 7097 = true := by decide +kernel

theorem checked_S506 (b : ℕ) (hl : 7084 ≤ b) (hh : b < 7098) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7084 ∨ b = 7085 ∨ b = 7086 ∨ b = 7087 ∨ b = 7088 ∨ b = 7089 ∨ b = 7090 ∨ b = 7091 ∨ b = 7092 ∨ b = 7093 ∨ b = 7094 ∨ b = 7095 ∨ b = 7096 ∨ b = 7097 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7084
  · exact block_7085
  · exact block_7086
  · exact block_7087
  · exact block_7088
  · exact block_7089
  · exact block_7090
  · exact block_7091
  · exact block_7092
  · exact block_7093
  · exact block_7094
  · exact block_7095
  · exact block_7096
  · exact block_7097

end BFAsymptotic.ExactNode.CachedNode22
