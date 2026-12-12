import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8078 : block 8078 = true := by decide +kernel
private theorem block_8079 : block 8079 = true := by decide +kernel
private theorem block_8080 : block 8080 = true := by decide +kernel
private theorem block_8081 : block 8081 = true := by decide +kernel
private theorem block_8082 : block 8082 = true := by decide +kernel
private theorem block_8083 : block 8083 = true := by decide +kernel
private theorem block_8084 : block 8084 = true := by decide +kernel
private theorem block_8085 : block 8085 = true := by decide +kernel
private theorem block_8086 : block 8086 = true := by decide +kernel
private theorem block_8087 : block 8087 = true := by decide +kernel
private theorem block_8088 : block 8088 = true := by decide +kernel
private theorem block_8089 : block 8089 = true := by decide +kernel
private theorem block_8090 : block 8090 = true := by decide +kernel
private theorem block_8091 : block 8091 = true := by decide +kernel

theorem checked_S577 (b : ℕ) (hl : 8078 ≤ b) (hh : b < 8092) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8078 ∨ b = 8079 ∨ b = 8080 ∨ b = 8081 ∨ b = 8082 ∨ b = 8083 ∨ b = 8084 ∨ b = 8085 ∨ b = 8086 ∨ b = 8087 ∨ b = 8088 ∨ b = 8089 ∨ b = 8090 ∨ b = 8091 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8078
  · exact block_8079
  · exact block_8080
  · exact block_8081
  · exact block_8082
  · exact block_8083
  · exact block_8084
  · exact block_8085
  · exact block_8086
  · exact block_8087
  · exact block_8088
  · exact block_8089
  · exact block_8090
  · exact block_8091

end BFAsymptotic.ExactNode.CachedNode22
