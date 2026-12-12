import BFAsymptotic.PackedNode5Shards.Base

namespace BFAsymptotic.ExactNode.PackedNode5
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

theorem block7 : block 7 = true := by decide +kernel
theorem block8 : block 8 = true := by decide +kernel
theorem block9 : block 9 = true := by decide +kernel
theorem block10 : block 10 = true := by decide +kernel
theorem block11 : block 11 = true := by decide +kernel
theorem block12 : block 12 = true := by decide +kernel
theorem block13 : block 13 = true := by decide +kernel

end BFAsymptotic.ExactNode.PackedNode5
