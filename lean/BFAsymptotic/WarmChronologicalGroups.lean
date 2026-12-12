import BFAsymptotic.WarmSSNumberedWords

namespace BFAsymptotic.WarmSampling

noncomputable section

/-- The two successive records of epoch `i*g+j`, in the actual order
[first, second]. No group is moved when the final count is known. -/
def groupCoordinate (N g : ℕ) : (Fin (N+1) × Fin g) × Fin 2 ≃ Fin (((N+1)*g)*2) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

@[simp] theorem groupCoordinate_val {N g : ℕ} (i : Fin (N+1)) (j : Fin g) (side : Fin 2) :
    (groupCoordinate N g ((i,j),side)).val = 2*(i.val*g+j.val)+side.val := by
  change side.val+2*(j.val+g*i.val) = 2*(i.val*g+j.val)+side.val
  ring

def chronologicalGroups (A : Type*) (N g : ℕ) :
    (Fin (((N+1)*g)*2) → A) ≃ (Fin (N+1) → Fin g → A × A) :=
  (Equiv.arrowCongr (groupCoordinate N g).symm (Equiv.refl A)).trans
    ((Equiv.curry _ _ _).trans
      ((Equiv.arrowCongr (Equiv.refl _) (finTwoArrowEquiv A)).trans (Equiv.curry _ _ _)))

@[simp] theorem chronologicalGroups_first {A : Type*} {N g : ℕ}
    (w : Fin (((N+1)*g)*2) → A) (i : Fin (N+1)) (j : Fin g) :
    (chronologicalGroups A N g w i j).1 = w (groupCoordinate N g ((i,j),0)) := rfl

@[simp] theorem chronologicalGroups_second {A : Type*} {N g : ℕ}
    (w : Fin (((N+1)*g)*2) → A) (i : Fin (N+1)) (j : Fin g) :
    (chronologicalGroups A N g w i j).2 = w (groupCoordinate N g ((i,j),1)) := rfl

end
end BFAsymptotic.WarmSampling
