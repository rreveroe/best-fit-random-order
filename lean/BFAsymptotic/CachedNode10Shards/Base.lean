import BFAsymptotic.CachedNode10Data
import BFAsymptotic.NodeBoundaryCache
import BFAsymptotic.NodeBoundaryArchive

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

def rootOK (j : Fin numRows) : Bool := rowCachedOK archivedBoundaryCache hint (numRows-1) 10 row 22 j
def block (b : ℕ) : Bool := localBlock rootOK (b*14) 14

end BFAsymptotic.ExactNode.CachedNode10
