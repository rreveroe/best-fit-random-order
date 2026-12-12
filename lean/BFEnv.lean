import Mathlib.Data.Fintype.Card

/- This is an environment probe, not a statement about bin packing. -/
example : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
