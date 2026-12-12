import BFAsymptotic.PackedNode5Data

namespace BFAsymptotic.ExactNode.PackedNode5
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

def rootOK (i : Fin numRows) : Bool := rowPackedOK (numRows-1) 5 row 22 i
def block (b : ℕ) : Bool := ((List.finRange numRows).drop (b*14) |>.take 14).all rootOK

end BFAsymptotic.ExactNode.PackedNode5
