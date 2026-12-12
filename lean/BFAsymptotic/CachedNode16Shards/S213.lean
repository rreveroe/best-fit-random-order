import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1917 : block 1917 = true := by decide +kernel
private theorem block_1918 : block 1918 = true := by decide +kernel
private theorem block_1919 : block 1919 = true := by decide +kernel
private theorem block_1920 : block 1920 = true := by decide +kernel
private theorem block_1921 : block 1921 = true := by decide +kernel
private theorem block_1922 : block 1922 = true := by decide +kernel
private theorem block_1923 : block 1923 = true := by decide +kernel
private theorem block_1924 : block 1924 = true := by decide +kernel
private theorem block_1925 : block 1925 = true := by decide +kernel

theorem checked_S213 (b : ℕ) (hl : 1917 ≤ b) (hh : b < 1926) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1917 ∨ b = 1918 ∨ b = 1919 ∨ b = 1920 ∨ b = 1921 ∨ b = 1922 ∨ b = 1923 ∨ b = 1924 ∨ b = 1925 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1917
  · exact block_1918
  · exact block_1919
  · exact block_1920
  · exact block_1921
  · exact block_1922
  · exact block_1923
  · exact block_1924
  · exact block_1925

end BFAsymptotic.ExactNode.CachedNode16
