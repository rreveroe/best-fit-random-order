import BFAsymptotic.PackedNode5Shards.Base

namespace BFAsymptotic.ExactNode.PackedNode5
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

theorem block0 : block 0 = true := by decide +kernel
theorem block1 : block 1 = true := by decide +kernel
theorem block2 : block 2 = true := by decide +kernel
theorem block3 : block 3 = true := by decide +kernel
theorem block4 : block 4 = true := by decide +kernel
theorem block5 : block 5 = true := by decide +kernel
theorem block6 : block 6 = true := by decide +kernel

end BFAsymptotic.ExactNode.PackedNode5
