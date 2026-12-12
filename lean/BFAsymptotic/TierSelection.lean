import BFAsymptotic.TierKey
import Mathlib.Data.Multiset.AddSub

namespace BFAsymptotic
open LiveLayerBox

namespace TierKey

def phase (k : TierKey) : ℕ := k.coarse.phase
@[simp] theorem phase_ofBox (b : LiveLayerBox) : (ofBox b).phase = b.phase := by simp [phase]

/-- Ordering among distinct keys whenever the lower-priority two phases
have at most one candidate. For equal mixed keys real residuals need not be equal. -/
def precedes (x y : TierKey) : Prop := x.phase < y.phase ∨ match x,y with
  | .mixed i,.mixed j => i < j
  | .triple u,.triple v => u < v
  | _,_ => False

theorem precedes_real (p : LayerScale) (b c : LiveLayerBox) (hb : b.active p) (hc : c.active p)
    (h : precedes (ofBox b) (ofBox c)) : b.free p < c.free p := by
  rcases h with h | h
  · exact phase_strict_free p b c hb hc (by simpa using h)
  · cases b with
    | single _ => exact False.elim h
    | pair a b => cases a <;> cases b <;> exact False.elim h
    | mixed i a =>
      cases c with
      | mixed j d => exact p.mixed_strict_tier_priority i j a d h hc
      | single _ | triple _ _ _ => exact False.elim h
      | pair a b => cases a <;> cases b <;> exact False.elim h
    | triple j k l =>
      cases c with
      | single _ | mixed _ _ => exact False.elim h
      | pair a b => cases a <;> cases b <;> exact False.elim h
      | triple a b c =>
        have hh : (-(innerOffset j+innerOffset k+innerOffset l) : ℤ) < -(innerOffset a+innerOffset b+innerOffset c) := h
        have hz : ((-(innerOffset j+innerOffset k+innerOffset l) : ℤ) : ℝ) <
            ((-(innerOffset a+innerOffset b+innerOffset c) : ℤ) : ℝ) := by exact_mod_cast hh
        simp only [free, LayerScale.tripleFree,Int.cast_neg] at hz ⊢
        linarith only [hz]

def sparse (s : List LiveLayerBox) : Prop :=
  s.countP (fun b => b.phase == 2) ≤ 1 ∧ s.countP (fun b => b.phase == 3) ≤ 1

private theorem sparse_key (s : List LiveLayerBox) (hs : sparse s) (b c : LiveLayerBox)
    (hb : b ∈ s) (hc : c ∈ s) (h : b.phase = c.phase) (hl : 2 ≤ b.phase) : ofBox b = ofBox c := by
  have hb' : b.phase = 2 ∨ b.phase = 3 := by
    have hu : b.phase ≤ 3 := by cases b <;> simp [LiveLayerBox.phase]
    omega
  have aux (k : ℕ) (hk : b.phase = k) (hh : s.countP (fun b => b.phase == k) ≤ 1) : b = c := by
    have hbf : b ∈ s.filter (fun b => b.phase == k) := List.mem_filter.mpr ⟨hb,by simp [hk]⟩
    have hcf : c ∈ s.filter (fun b => b.phase == k) := List.mem_filter.mpr ⟨hc,by simp [← h,hk]⟩
    rw [List.countP_eq_length_filter] at hh
    generalize he : s.filter (fun b => b.phase == k) = out at hbf hcf hh
    cases out with
    | nil => simp at hbf
    | cons x xs =>
      cases xs with
      | nil => simpa using (List.mem_singleton.mp hbf).trans (List.mem_singleton.mp hcf).symm
      | cons y ys => simp at hh
  rcases hb' with h₂ | h₃
  · exact congrArg ofBox (aux 2 h₂ hs.1)
  · exact congrArg ofBox (aux 3 h₃ hs.2)

theorem key_compare (s : List LiveLayerBox) (hs : sparse s) (b c : LiveLayerBox) (hb : b ∈ s) (hc : c ∈ s) :
    ofBox b = ofBox c ∨ precedes (ofBox b) (ofBox c) ∨ precedes (ofBox c) (ofBox b) := by
  rcases lt_trichotomy b.phase c.phase with h | h | h
  · exact Or.inr (Or.inl (Or.inl (by simpa using h)))
  · by_cases hge : 2 ≤ b.phase
    · exact Or.inl (sparse_key s hs b c hb hc h hge)
    · cases b <;> cases c <;> simp only [LiveLayerBox.phase] at h hge <;> try omega
      case neg.mixed.mixed i a j d =>
        rcases lt_trichotomy i j with h | rfl | h
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr h))
      case neg.triple.triple j k l a b c =>
        rcases lt_trichotomy (-(innerOffset j+innerOffset k+innerOffset l)) (-(innerOffset a+innerOffset b+innerOffset c)) with h | h | h
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inl (congrArg TierKey.triple h)
        · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl (by simpa using h)))

private theorem no_phase_count {s : List LiveLayerBox} {k : ℕ} (hn : ∀ b ∈ s, b.phase ≠ k) :
    s.countP (fun b => b.phase == k) = 0 := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [List.countP_cons, if_neg (by simpa using hn b (by simp)),ih (fun c hc => hn c (by simp [hc])),Nat.add_zero]

private theorem new_low_pair (p : LayerScale) (b : LiveLayerBox) (a : LayerLetter) (i : ℕ)
    (hi : i = 2 ∨ i = 3) (c : LiveLayerBox) (hc : c ∈ (LiveLayerBox.after p b a).toList) (hp : c.phase = i) :
    ∃ x y : SmallType, b = .single (.small x) ∧ a = .small y ∧ i = 2 := by
  have only_keep (d : LiveLayerBox) (h : c ∈ (keep p d).toList) : c = d := by
    unfold keep at h
    split at h
    · exact List.mem_singleton.mp h
    · simp at h
  cases b with
  | triple _ _ _ | mixed _ _ => simp [LiveLayerBox.after] at hc
  | pair x y =>
    cases x <;> cases y <;> cases a with
    | large _ => simp [LiveLayerBox.after] at hc
    | small a =>
      cases a <;> try solve | simp [LiveLayerBox.after] at hc
      all_goals
        have he := only_keep _ hc
        rw [he] at hp
        simp only [LiveLayerBox.phase] at hp
        omega
  | single b =>
    cases b with
    | large j =>
      cases a with
      | large _ => simp [LiveLayerBox.after] at hc
      | small a =>
        have he := only_keep _ hc
        rw [he] at hp
        simp only [LiveLayerBox.phase] at hp
        omega
    | small b =>
      cases a with
      | small a =>
        have he : c = .pair b a := by simpa [LiveLayerBox.after] using hc
        rw [he] at hp
        exact ⟨b,a,rfl,rfl,hp.symm⟩
      | large j =>
        have he := only_keep _ hc
        rw [he] at hp
        simp only [LiveLayerBox.phase] at hp
        omega

/-- High-priority serving never creates a pair or a singleton. A new
pair requires that every old pair has already been ruled out by BF. -/
theorem sparse_step (p : LayerScale) (a : LayerLetter) {s t : List LiveLayerBox} {o : ℕ}
    (h : LayerStep p a s t o) (hs : sparse s) (ha : ∀ b ∈ s, b.active p) : sparse t := by
  cases h with
  | openBin s hn =>
    have h3 : s.countP (fun b => b.phase == 3) = 0 := by
      apply no_phase_count
      intro b hb he
      cases b <;> simp only [LiveLayerBox.phase] at he <;> try omega
      next a' => exact not_lt_of_ge (p.any_two_fit a' a) (hn _ hb)
    constructor
    · rw [List.countP_append]
      change s.countP (fun b => b.phase == 2) + 0 ≤ 1
      simpa using hs.1
    · rw [List.countP_append]
      change s.countP (fun b => b.phase == 3) + 1 ≤ 1
      omega
  | place pre b post hfit hpre hpost =>
    have hlow (i : ℕ) (hi : i = 2 ∨ i = 3) (hcount : (pre++b::post).countP (fun b => b.phase == i) ≤ 1) :
        (pre ++ (LiveLayerBox.after p b a).toList ++ post).countP (fun b => b.phase == i) ≤ 1 := by
      by_cases hh : ∃ c ∈ (LiveLayerBox.after p b a).toList, c.phase = i
      · obtain ⟨c,hc,hci⟩ := hh
        obtain ⟨x,y,rfl,rfl,rfl⟩ := new_low_pair p b a i hi c hc hci
        have hnone (c : LiveLayerBox) (hc : c ∈ pre++(.single (.small x) : LiveLayerBox)::post) : c.phase ≠ 2 := by
          intro hp
          have hactive := ha c hc
          cases c <;> simp only [LiveLayerBox.phase] at hp <;> try omega
          case pair z w =>
            have hf := p.pair_accepts_small z w y
            have hstrict := phase_strict_free p (.pair z w) (.single (.small x)) hactive (single_active p _) (by exact Nat.lt_succ_self 2)
            rcases List.mem_append.mp hc with hp | hp
            · exact (not_lt_of_ge (hpre _ hp hf).le) hstrict
            · rcases List.mem_cons.mp hp with he | hp
              · cases he
              · exact (not_lt_of_ge (hpost _ hp hf)) hstrict
        have hp := no_phase_count (fun c hc => hnone c (List.mem_append_left _ hc))
        have hq := no_phase_count (fun c hc => hnone c (List.mem_append_right _ (List.mem_cons_of_mem _ hc)))
        rw [List.countP_append,List.countP_append]
        change pre.countP (fun b => b.phase == 2) + 1 + post.countP (fun b => b.phase == 2) ≤ 1
        omega
      · have he : (LiveLayerBox.after p b a).toList.countP (fun b => b.phase == i) = 0 :=
          no_phase_count (fun c hc hi => hh ⟨c,hc,hi⟩)
        simp only [List.countP_append,List.countP_cons] at hcount ⊢
        rw [he,add_zero]
        split at hcount <;> omega
    exact ⟨hlow 2 (Or.inl rfl) hs.1,hlow 3 (Or.inr rfl) hs.2⟩

end TierKey
end BFAsymptotic
