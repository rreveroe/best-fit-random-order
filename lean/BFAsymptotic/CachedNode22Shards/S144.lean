import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2016 : block 2016 = true := by decide +kernel
private theorem block_2017 : block 2017 = true := by decide +kernel
private theorem block_2018 : block 2018 = true := by decide +kernel
private theorem block_2019 : block 2019 = true := by decide +kernel
private theorem block_2020 : block 2020 = true := by decide +kernel
private theorem block_2021 : block 2021 = true := by decide +kernel
private theorem block_2022 : block 2022 = true := by decide +kernel
private theorem block_2023 : block 2023 = true := by decide +kernel
private theorem block_2024 : block 2024 = true := by decide +kernel
private theorem block_2025 : block 2025 = true := by decide +kernel
private theorem block_2026 : block 2026 = true := by decide +kernel
private theorem block_2027 : block 2027 = true := by decide +kernel
private theorem block_2028 : block 2028 = true := by decide +kernel
private theorem block_2029 : block 2029 = true := by decide +kernel

theorem checked_S144 (b : ℕ) (hl : 2016 ≤ b) (hh : b < 2030) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2016 ∨ b = 2017 ∨ b = 2018 ∨ b = 2019 ∨ b = 2020 ∨ b = 2021 ∨ b = 2022 ∨ b = 2023 ∨ b = 2024 ∨ b = 2025 ∨ b = 2026 ∨ b = 2027 ∨ b = 2028 ∨ b = 2029 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2016
  · exact block_2017
  · exact block_2018
  · exact block_2019
  · exact block_2020
  · exact block_2021
  · exact block_2022
  · exact block_2023
  · exact block_2024
  · exact block_2025
  · exact block_2026
  · exact block_2027
  · exact block_2028
  · exact block_2029

end BFAsymptotic.ExactNode.CachedNode22
