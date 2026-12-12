import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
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

theorem checked_S224 (b : ℕ) (hl : 2016 ≤ b) (hh : b < 2025) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2016 ∨ b = 2017 ∨ b = 2018 ∨ b = 2019 ∨ b = 2020 ∨ b = 2021 ∨ b = 2022 ∨ b = 2023 ∨ b = 2024 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2016
  · exact block_2017
  · exact block_2018
  · exact block_2019
  · exact block_2020
  · exact block_2021
  · exact block_2022
  · exact block_2023
  · exact block_2024

end BFAsymptotic.ExactNode.CachedNode16
