import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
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

theorem checked_S288 (b : ℕ) (hl : 2016 ≤ b) (hh : b < 2023) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2016 ∨ b = 2017 ∨ b = 2018 ∨ b = 2019 ∨ b = 2020 ∨ b = 2021 ∨ b = 2022 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2016
  · exact block_2017
  · exact block_2018
  · exact block_2019
  · exact block_2020
  · exact block_2021
  · exact block_2022

end BFAsymptotic.ExactNode.CachedNode15Sorted
