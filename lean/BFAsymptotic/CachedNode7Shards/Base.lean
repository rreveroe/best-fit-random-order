import BFAsymptotic.CachedNode7Data
import BFAsymptotic.NodeBoundaryCache
import BFAsymptotic.NodeBoundaryArchive

namespace BFAsymptotic.ExactNode.CachedNode7
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

def rootOK (j : Fin numRows) : Bool := rowCachedOK archivedBoundaryCache hint (numRows-1) 7 row 22 j
def block (b : ℕ) : Bool := localBlock rootOK (b*14) 14

end BFAsymptotic.ExactNode.CachedNode7
