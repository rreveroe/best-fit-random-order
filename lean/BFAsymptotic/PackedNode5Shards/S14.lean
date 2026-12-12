import BFAsymptotic.PackedNode5Shards.Base

namespace BFAsymptotic.ExactNode.PackedNode5
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

theorem block98 : block 98 = true := by decide +kernel
theorem block99 : block 99 = true := by decide +kernel
theorem block100 : block 100 = true := by decide +kernel
theorem block101 : block 101 = true := by decide +kernel
theorem block102 : block 102 = true := by decide +kernel
theorem block103 : block 103 = true := by decide +kernel
theorem block104 : block 104 = true := by decide +kernel

end BFAsymptotic.ExactNode.PackedNode5
