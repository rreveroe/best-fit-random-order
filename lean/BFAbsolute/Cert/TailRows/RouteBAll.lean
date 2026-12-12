import BFAbsolute.Cert.TailRows.G_a01_0
import BFAbsolute.Cert.TailRows.G_a01_1
import BFAbsolute.Cert.TailRows.G_a01_2
import BFAbsolute.Cert.TailRows.G_a01_4
import BFAbsolute.Cert.TailRows.G_a01_7
import BFAbsolute.Cert.TailRows.G_a14_0
import BFAbsolute.Cert.TailRows.G_a14_1
import BFAbsolute.Cert.TailRows.G_a14_2
import BFAbsolute.Cert.TailRows.G_a14_4
import BFAbsolute.Cert.TailRows.G_a14_7
import BFAbsolute.Cert.TailRows.G_a49_0
import BFAbsolute.Cert.TailRows.G_a49_1
import BFAbsolute.Cert.TailRows.G_a49_2
import BFAbsolute.Cert.TailRows.G_a49_4
import BFAbsolute.Cert.TailRows.G_a49_7
import BFAbsolute.Cert.TailRows.G_a917_0
import BFAbsolute.Cert.TailRows.G_a917_1
import BFAbsolute.Cert.TailRows.G_a917_2
import BFAbsolute.Cert.TailRows.G_a917_4
import BFAbsolute.Cert.TailRows.G_a917_7
import BFAbsolute.Cert.TailIntervals.Band_a01
import BFAbsolute.Cert.TailIntervals.Band_a14
import BFAbsolute.Cert.TailIntervals.Band_a49
import BFAbsolute.Cert.TailIntervals.Band_a917

namespace BFAbsolute.Cert.TailRows

open BFAbsolute.Tail BFAbsolute.Cert.CellArithmetic

private theorem r3Chunk {b : DeficitBand}
    (h : ∀ i : Fin 1000, ∃ c, RowOK b i .r3 c) (t : Fin 50) : ChunkOK b .r3 (20 * t.val) 20 := by
  intro j hj
  exact h ⟨20 * t.val + j.val, hj⟩

/-- The checked old relations and checked interval relation cover all rows. -/
theorem bands149 : AllRowsOK := by
  apply allRows_of_chunks
  intro b z t
  cases b <;> cases z
  · exact group_a01_0 t
  · exact group_a01_1 t
  · exact group_a01_2 t
  · exact r3Chunk BFAbsolute.Cert.TailIntervals.Band_a01.rows t
  · exact group_a01_4 t
  · exact group_a01_7 t
  · exact group_a14_0 t
  · exact group_a14_1 t
  · exact group_a14_2 t
  · exact r3Chunk BFAbsolute.Cert.TailIntervals.Band_a14.rows t
  · exact group_a14_4 t
  · exact group_a14_7 t
  · exact group_a49_0 t
  · exact group_a49_1 t
  · exact group_a49_2 t
  · exact r3Chunk BFAbsolute.Cert.TailIntervals.Band_a49.rows t
  · exact group_a49_4 t
  · exact group_a49_7 t
  · exact group_a917_0 t
  · exact group_a917_1 t
  · exact group_a917_2 t
  · exact r3Chunk BFAbsolute.Cert.TailIntervals.Band_a917.rows t
  · exact group_a917_4 t
  · exact group_a917_7 t

#check bands149
#print axioms bands149

end BFAbsolute.Cert.TailRows
