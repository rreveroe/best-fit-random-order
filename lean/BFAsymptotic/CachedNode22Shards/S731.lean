import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10234 : block 10234 = true := by decide +kernel
private theorem block_10235 : block 10235 = true := by decide +kernel
private theorem block_10236 : block 10236 = true := by decide +kernel
private theorem block_10237 : block 10237 = true := by decide +kernel
private theorem block_10238 : block 10238 = true := by decide +kernel
private theorem block_10239 : block 10239 = true := by decide +kernel
private theorem block_10240 : block 10240 = true := by decide +kernel
private theorem block_10241 : block 10241 = true := by decide +kernel
private theorem block_10242 : block 10242 = true := by decide +kernel
private theorem block_10243 : block 10243 = true := by decide +kernel
private theorem block_10244 : block 10244 = true := by decide +kernel
private theorem block_10245 : block 10245 = true := by decide +kernel
private theorem block_10246 : block 10246 = true := by decide +kernel
private theorem block_10247 : block 10247 = true := by decide +kernel

theorem checked_S731 (b : ℕ) (hl : 10234 ≤ b) (hh : b < 10248) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10234 ∨ b = 10235 ∨ b = 10236 ∨ b = 10237 ∨ b = 10238 ∨ b = 10239 ∨ b = 10240 ∨ b = 10241 ∨ b = 10242 ∨ b = 10243 ∨ b = 10244 ∨ b = 10245 ∨ b = 10246 ∨ b = 10247 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10234
  · exact block_10235
  · exact block_10236
  · exact block_10237
  · exact block_10238
  · exact block_10239
  · exact block_10240
  · exact block_10241
  · exact block_10242
  · exact block_10243
  · exact block_10244
  · exact block_10245
  · exact block_10246
  · exact block_10247

end BFAsymptotic.ExactNode.CachedNode22
