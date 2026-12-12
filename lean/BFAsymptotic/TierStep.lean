import BFAsymptotic.TierSelection
import BFAsymptotic.EnvelopeActions

namespace BFAsymptotic
open LiveLayerBox
namespace TierKey

abbrev Bag := Multiset TierKey

def stock (s : List LiveLayerBox) : Bag := (s.map ofBox : List TierKey)

@[simp] theorem mem_stock (s : List LiveLayerBox) (k : TierKey) :
    k ∈ stock s ↔ ∃ b ∈ s, ofBox b = k := List.mem_map

inductive Move (a : LayerLetter) : Bag → Bag → ℕ → Prop where
  | openBin (s : Bag) (h : ∀ b ∈ s, ¬fits a b) : Move a s (.single a ::ₘ s) 1
  | place (s : Bag) (b : TierKey) (hm : b ∈ s) (hf : fits a b)
      (hmin : ∀ c ∈ s, fits a c → ¬precedes c b) :
      Move a s (s.erase b + ((after b a).toList : List TierKey)) 0

/-- Real BF picks a key that fits and has no better eligible key. Same-key
mixed boxes can have different real residuals, but both are deleted. -/
theorem refines (p : LayerScale) (a : LayerLetter) {s t : List LiveLayerBox} {o : ℕ}
    (h : LayerStep p a s t o) (ha : ∀ b ∈ s, b.active p) : Move a (stock s) (stock t) o := by
  cases h with
  | openBin s hn =>
    have he : stock (s++[LiveLayerBox.single a]) = .single a ::ₘ stock s := by
      unfold stock; rw [List.map_append, ← Multiset.coe_add, add_comm]; rfl
    rw [he]
    refine Move.openBin _ (fun k hk hf => ?_)
    obtain ⟨b,hb,rfl⟩ := (mem_stock _ _).mp hk
    exact not_lt_of_ge ((fits_iff p _ _ (ha _ hb)).mp hf) (hn b hb)
  | place pre b post hf hp hq =>
    let s := pre++b::post
    have hb : b ∈ s := by simp [s]
    have hs : ∀ k ∈ stock s, fits a k → ¬precedes k (ofBox b) := by
      intro k hk hfit hpr
      obtain ⟨c,hc,rfl⟩ := (mem_stock _ _).mp hk
      have hlt := precedes_real p c b (ha _ hc) (ha _ hb) hpr
      have hfc := (fits_iff p _ _ (ha _ hc)).mp hfit
      rcases List.mem_append.mp hc with hc | hc
      · exact not_lt_of_ge (hp _ hc hfc).le hlt
      · rcases List.mem_cons.mp hc with he | hc
        · subst c; exact (lt_irrefl _) hlt
        · exact not_lt_of_ge (hq _ hc hfc) hlt
    have hm := Move.place (stock s) (ofBox b) ((mem_stock _ _).mpr ⟨b,hb,rfl⟩) ((fits_iff p _ _ (ha _ hb)).mpr hf) hs
    convert hm using 2
    have he : (LiveLayerBox.after p b a).toList.map ofBox = (after (ofBox b) a).toList := by
      rw [← after_map p b a]; cases LiveLayerBox.after p b a <;> rfl
    simp only [stock,s,List.map_append,List.map_cons,← Multiset.coe_add,he]
    let A : Bag := pre.map ofBox
    let B : Bag := post.map ofBox
    let C : Bag := (after (ofBox b) a).toList
    change A + C + B = (A + (ofBox b ::ₘ B)).erase (ofBox b) + C
    rw [add_comm A (ofBox b ::ₘ B),Multiset.cons_add,Multiset.erase_cons_head]
    ac_rfl

theorem stock_comparable (s : List LiveLayerBox) (hs : sparse s) :
    ∀ b ∈ stock s, ∀ c ∈ stock s, b = c ∨ precedes b c ∨ precedes c b := by
  intro b hb c hc
  obtain ⟨b',hb',rfl⟩ := (mem_stock _ _).mp hb
  obtain ⟨c',hc',rfl⟩ := (mem_stock _ _).mp hc
  exact key_compare s hs b' c' hb' hc'

/-- Abstract selection is deterministic on reachable key multisets even
though the real sharing rule still uses the exact opening order for ties. -/
theorem move_unique {a : LayerLetter} {s t u : Bag} {o v : ℕ}
    (hs : ∀ b ∈ s, ∀ c ∈ s, b = c ∨ precedes b c ∨ precedes c b)
    (ht : Move a s t o) (hu : Move a s u v) : t = u ∧ o = v := by
  cases ht with
  | openBin hn =>
    cases hu with
    | openBin _ => exact ⟨rfl,rfl⟩
    | place c hc hf _ => exact False.elim (hn c hc hf)
  | place b hb hf hp =>
    cases hu with
    | openBin hn => exact False.elim (hn b hb hf)
    | place c hc hcf hcp =>
      rcases hs b hb c hc with h | h | h
      · subst c; exact ⟨rfl,rfl⟩
      · exact False.elim (hcp b hb hf h)
      · exact False.elim (hp c hc hcf h)

end TierKey
end BFAsymptotic
