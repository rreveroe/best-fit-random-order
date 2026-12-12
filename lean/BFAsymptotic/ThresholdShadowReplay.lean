import BFAsymptotic.ThresholdWideProjection
import BFAsymptotic.ThresholdBucketCDF

namespace BFAsymptotic
open BFShared
open scoped Classical

noncomputable section

/-- Translate at the current physical state. The coordinates of narrow
boxes remain allocated in the shadow, as inert addresses. -/
def middleRecipe (w x : ℝ) (physical : State) : WarmClock.Extra :=
  match target physical x with
  | none => .openBox x
  | some i => if 1-physical.get i ≤ w then .skip else .fillBox i.val x

def applyExtra (z : State) : WarmClock.Extra → State
  | .skip => z
  | .openBox x => z++[x]
  | .fillBox j x => if hj : j < z.length then z.set j (z[j]+x) else z

theorem middle_recipe_legal (w x : ℝ) (s z : State) (h : WideAgree w s z) (hx : 0 < x) (hcap : x ≤ 1) :
    WarmMove z (applyExtra z (middleRecipe w x s)) ∧ WideAgree w (step s x) (applyExtra z (middleRecipe w x s)) := by
  cases ht : target s x with
  | none =>
    simp only [middleRecipe,ht,applyExtra,step]
    exact ⟨.extraOpen z x hx hcap,wide_append_same h x⟩
  | some i =>
    by_cases hn : 1-s.get i ≤ w
    · simp only [middleRecipe,ht,if_pos hn,applyExtra,step]
      exact ⟨.skip z,wide_ignore_narrow h i x hx.le hn⟩
    · let j := Fin.cast h.length_eq i
      have hh : s.get i = z.get j := by
        rcases wide_at h i with he | he
        · exact he
        · exact False.elim (hn he.1)
      have hfit := ((target_eq_some_iff s x i).mp ht).1
      have hj : i.val < z.length := j.isLt
      simp only [middleRecipe,ht,if_neg hn,applyExtra,dif_pos hj,step]
      exact ⟨.extraFill z j x hx (hh ▸ hfit),wide_set h i _ _ (Or.inl (congrArg (fun a : ℝ => a+x) hh))⟩

def shadowTick (u w x : ℝ) (s z : State) : State :=
  if x ≤ u then z else if w < x then step z x else applyExtra z (middleRecipe w x s)

def shadowClock (s z : State) (xs : List ℝ) (u w : ℝ) : ℕ → State
  | 0 => z
  | j+1 => if hj : j < xs.length then shadowTick u w xs[j] (blockFrame s xs j) (shadowClock s z xs u w j)
           else shadowClock s z xs u w j

theorem survivor_load (s : State) (xs : List ℝ) (i : Fin s.length) (k : ℕ) (hk : k ≤ xs.length)
    (h : ∀ a : Fin xs.length, blockDest s xs a ≠ i.val) : loadAt (blockFrame s xs k) i.val = s.get i := by
  rw [block_load_received _ _ _ _ hk]
  have hz : received s xs i.val k = 0 := by
    unfold received
    apply Finset.sum_eq_zero
    intro a _
    exact if_neg (fun he => h a he.2)
  simp only [hz,add_zero,loadAt,List.getElem?_eq_getElem i.isLt,Option.getD_some,List.get_eq_getElem]

/-- The shadow of a high block preserves both the wide view (with stable
addresses) and the exact total new-bin count. The recipe contains no
survivor index, so the same causal choice is made on all compatible
histories before finding which old box survives. -/
theorem wide_projection_of_survivor (s : State) (xs : List ℝ) (u w : ℝ)
    (hx : ∀ x ∈ xs, 0 < x ∧ x ≤ 1)
    (p : Fin s.length) (hp : u ≤ 1-s.get p ∧ 1-s.get p ≤ w)
    (hsurv : ∀ a : Fin xs.length, blockDest s xs a ≠ p.val)
    (k : ℕ) (hk : k ≤ xs.length) : WideAgree w (blockFrame s xs k) (shadowClock s s xs u w k) := by
  induction k with
  | zero => exact wide_same w s
  | succ k ih =>
    let i : Fin xs.length := ⟨k,Nat.lt_of_succ_le hk⟩
    let a := blockFrame s xs k
    let z := shadowClock s s xs u w k
    let x := xs.get i
    have hn : 0 < x ∧ x ≤ 1 := hx _ (List.get_mem _ _)
    have h := ih (Nat.le_of_succ_le hk)
    have he := blockFrame_succ s xs i
    change blockFrame s xs (k+1) = step a x at he
    rw [he,shadowClock,dif_pos i.isLt]
    change WideAgree w (step a x) (shadowTick u w x a z)
    by_cases hxu : x ≤ u
    · have hrel := frame_reach s xs (fun y hy => (hx y hy).1.le) (show 0 ≤ k from Nat.zero_le _)
      have hl : s.length ≤ a.length := (warm_reach_extends hrel).1
      let p' := p.castLE hl
      have hf : a.get p' = s.get p := by
        have he := survivor_load s xs p k (Nat.le_of_succ_le hk) hsurv
        change loadAt a p.val = s.get p at he
        rw [show p.val = p'.val from rfl] at he
        simpa only [loadAt,List.getElem?_eq_getElem p'.isLt,Option.getD_some,List.get_eq_getElem] using he
      simp only [shadowTick,if_pos hxu]
      exact wide_agree_skip u w x a z h hn.1.le hxu p' (by rw [hf]; exact hp)
    · by_cases hwide : w < x
      · simp only [shadowTick,if_neg hxu,if_pos hwide]
        exact wide_agree_core_step w x a z h hwide
      · simp only [shadowTick,if_neg hxu,if_neg hwide]
        exact (middle_recipe_legal w x a z h hn.1 hn.2).2

/-- Head-data selection followed by pathwise projection. Its first three
outputs can be selected before seeing the word: the band and its width
in the fixed empirical CDF. -/
theorem high_inventory_projection (s : State) (t : ℝ) (ht : 0 < t) (F : ℝ → ℝ) (δ : ℝ) (hd : 0 < δ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (Q : ℕ)
    (hhigh : (1+⌊1/δ⌋₊)*Q < ((Finset.univ : Finset (Fin s.length)).filter (fun i => t ≤ 1-s.get i)).card) :
    ∃ u w : ℝ, t ≤ u ∧ u ≤ w ∧ F w-F u ≤ δ ∧
      ∀ (xs : List ℝ), (∀ x ∈ xs, 0 < x ∧ x ≤ 1) →
        ((xs.filter (fun x => decide (t < x))).length:ℝ)+1+2*fillerVolume t xs/t ≤ Q →
        ∀ k ≤ xs.length, WideAgree w (blockFrame s xs k) (shadowClock s s xs u w k) := by
  obtain ⟨u,w,hu,hw,hcdf,h⟩ := high_head_bucket_band s t ht F δ hd hF Q hhigh
  refine ⟨u,w,hu,hw,hcdf,?_⟩
  intro xs hx hQ k hk
  obtain ⟨p,hp₁,hp₂,hp⟩ := h xs (fun a ha => (hx a ha).1) hQ
  exact wide_projection_of_survivor s xs u w hx p ⟨hp₁,hp₂⟩ hp k hk

end
end BFAsymptotic
