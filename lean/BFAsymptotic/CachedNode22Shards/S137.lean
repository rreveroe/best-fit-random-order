import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1918 : block 1918 = true := by decide +kernel
private theorem block_1919 : block 1919 = true := by decide +kernel
private theorem block_1920 : block 1920 = true := by decide +kernel
private theorem block_1921 : block 1921 = true := by decide +kernel
private theorem block_1922 : block 1922 = true := by decide +kernel
private theorem block_1923 : block 1923 = true := by decide +kernel
private theorem block_1924 : block 1924 = true := by decide +kernel
private theorem block_1925 : block 1925 = true := by decide +kernel
private theorem block_1926 : block 1926 = true := by decide +kernel
private theorem block_1927 : block 1927 = true := by decide +kernel
private theorem block_1928 : block 1928 = true := by decide +kernel
private theorem block_1929 : block 1929 = true := by decide +kernel
private theorem block_1930 : block 1930 = true := by decide +kernel
private theorem block_1931 : block 1931 = true := by decide +kernel

theorem checked_S137 (b : ℕ) (hl : 1918 ≤ b) (hh : b < 1932) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1918 ∨ b = 1919 ∨ b = 1920 ∨ b = 1921 ∨ b = 1922 ∨ b = 1923 ∨ b = 1924 ∨ b = 1925 ∨ b = 1926 ∨ b = 1927 ∨ b = 1928 ∨ b = 1929 ∨ b = 1930 ∨ b = 1931 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1918
  · exact block_1919
  · exact block_1920
  · exact block_1921
  · exact block_1922
  · exact block_1923
  · exact block_1924
  · exact block_1925
  · exact block_1926
  · exact block_1927
  · exact block_1928
  · exact block_1929
  · exact block_1930
  · exact block_1931

end BFAsymptotic.ExactNode.CachedNode22
