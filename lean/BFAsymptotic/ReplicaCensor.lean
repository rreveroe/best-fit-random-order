import BFAsymptotic.ReplicaReturnMoment
import BFAsymptotic.SignedReturnLimit
import BFAsymptotic.StoppedLower

namespace BFAsymptotic.Bellman
open CycleLaw BFShared Filter

noncomputable section
variable {D : Data} (V : Valid D)

private def gain (s : State D) : ℝ := s.physical.full.length

private theorem gain_start (V : Valid D) : gain (State.start D V) = 0 := by
  change ((0 : ℕ) : ℝ) = 0
  exact Nat.cast_zero

private theorem net_eq (s : State D) (a : ReplicaType) :
    State.net s.physical a = gain (s.next V a)-gain s-(rate : ℝ) := by
  have hn : s.physical.full.length ≤ (s.physical.next a).full.length := by
    rw [ReplicaLift.next_full]
    cases ht : target s.physical.full (sizeOfType a) <;> simp [step,ht]
  change (State.reward s.physical a : ℝ)-_ = _
  rw [State.reward, Nat.cast_sub hn]
  rfl

private theorem L_at_empty (V : Valid D) (s : State D) (h : s.index = 0) : s.L = 0 := by
  have hb := (rowBounds D V s.bounded).2.2.2
  rw [if_pos h] at hb
  have hx : s.excess = 0 := s.over.resolve_right fun hs => by
    have he := (rowBounds D V s.bounded).2.1.mpr h
    simp [sat,he] at hs
  have hhigh : s.highL ≤ 0 := by
    unfold State.highL
    have hc : (highLower : ℝ) ≤ 0 := by norm_num
    exact (sub_le_self _ (by positivity)).trans hc
  unfold State.L
  simp only [hx,if_pos,hb.2.1, Rat.cast_zero,max_eq_left hhigh]

private def Lcap (D : Data) : ℝ := ∑ i : Fin D.length, |((D.row i).lower : ℝ)|
private theorem Lcap_nonneg (D : Data) : 0 ≤ Lcap D := Finset.sum_nonneg fun _ _ => abs_nonneg _
private theorem L_le_cap (s : State D) : s.L ≤ Lcap D := by
  let i : Fin D.length := ⟨s.index,s.bounded⟩
  have hc' : |((D.row i).lower : ℝ)| ≤ Lcap D :=
    Finset.single_le_sum (f := fun j : Fin D.length => |((D.row j).lower : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hb : ((D.row s.index).lower : ℝ) ≤ Lcap D := (le_abs_self _).trans hc'
  have hc : (highLower : ℝ) ≤ 0 := by norm_num
  have h := (sub_le_self (highLower : ℝ) (by positivity : (0 : ℝ) ≤ (rate : ℝ)*(23/3)*inventory s.physical.view)).trans (hc.trans (Lcap_nonneg D))
  unfold State.L
  split
  · exact max_le hb h
  · exact h

abbrev Tracked (D : Data) := State D × List ReplicaType

def advance (s : Tracked D) (a : ReplicaType) : Tracked D := (s.1.next V a,s.2++[a])

def goes (s : Tracked D) : Prop := s.1.index ≠ 0

def pay (s : Tracked D) (a : ReplicaType) : ℝ := State.net s.1.physical a

def lower (s : Tracked D) : ℝ := s.1.L

def signedCut (early : Tracked D → Prop) : (n : ℕ) → (Fin n → ReplicaType) → ℝ
  | 0, _ => 0
  | n+1, w =>
    let s := advance V (State.start D V,[]) (w 0)
    pay (State.start D V,[]) (w 0) +
      stoppedNet (advance V) goes early pay lower n s (Fin.tail w)

private theorem track_stopped (n : ℕ) (s : Tracked D) (w : Fin n → ReplicaType) :
    stoppedNet (advance V) goes (fun _ => False) pay lower n s w =
    stoppedNet (State.next V) (fun t => t.index ≠ 0) (fun _ => False) (fun t => State.net t.physical) State.L n s.1 w := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    by_cases hs : s.1.index ≠ 0
    · simp only [stoppedNet, goes, not_false_eq_true, pay]
      rw [ih (advance V s (w 0)) (Fin.tail w)]
      rfl
    · simp [stoppedNet, goes, hs, lower]

private theorem stopped_plain (n : ℕ) (s : State D) (w : Fin n → ReplicaType) :
    let k := truncatedExit (State.next V) (fun t => t.index ≠ 0) n s w
    let t := ((List.ofFn w).take k).foldl (State.next V) s
    stoppedNet (State.next V) (fun t => t.index ≠ 0) (fun _ => False) (fun t => State.net t.physical) State.L n s w =
    gain t - gain s - (rate : ℝ)*k + t.L := by
  have he : (fun t : State D => State.net t.physical) = fun t a => gain (t.next V a)-gain t-(rate : ℝ) :=
    funext (fun t => funext (net_eq V t))
  rw [he]
  have h := stoppedNet_trace (State.next V) (fun t => t.index ≠ 0) (fun _ => False) gain State.L (rate : ℝ) n s w
  simpa only [not_false_eq_true,and_true] using h

theorem signed_uncut_observation (n : ℕ) (w : Fin n → ReplicaType) :
    let k := positiveCut V n w
    let t := ((List.ofFn w).take k).foldl (State.next V) (State.start D V)
    signedCut V (fun _ => False) n w = gain t - (rate : ℝ)*k + t.L := by
  cases n with
  | zero =>
    have h := L_at_empty V (State.start D V) rfl
    simp only [signedCut,positiveCut,List.take_zero,List.foldl_nil, Nat.cast_zero, mul_zero, sub_zero,h,add_zero,gain_start]
  | succ n =>
    dsimp only [signedCut,positiveCut]
    rw [track_stopped V,stopped_plain V, List.ofFn_succ, Nat.add_comm 1, List.take_succ_cons, List.foldl_cons]
    unfold pay
    rw [net_eq V]
    let s := (State.start D V).next V (w 0)
    let k := truncatedExit (State.next V) (fun s => s.index ≠ 0) n s (Fin.tail w)
    let t := ((List.ofFn (Fin.tail w)).take k).foldl (State.next V) s
    change gain s - gain (State.start D V) - (rate : ℝ) + (gain t - gain s - (rate : ℝ)*k + t.L) =
      gain t - (rate : ℝ)*(↑(k+1) : ℝ) + t.L
    rw [gain_start]
    push_cast
    ring

/-- Finite adaptation: omit an early cut and continue on fresh independent
arrivals, without charging a second value at the early-cut boundary. -/
theorem signed_cut_compare (early : Tracked D → Prop) (n k : ℕ) :
    (replicaLetterLaw.iid (n+1)).average (signedCut V early (n+1)) ≤
      (replicaLetterLaw.iid (k+n+1)).average (signedCut V (fun _ => False) (k+n+1)) := by
  let s := (State.start D V,([] : List ReplicaType))
  rw [iid_average_cons_add _ n _ (pay s)
        (fun a => stoppedNet (advance V) goes early pay lower n (advance V s a)) (fun _ _ => rfl),
      iid_average_cons_add _ (k+n) _ (pay s)
        (fun a => stoppedNet (advance V) goes (fun _ => False) pay lower (k+n) (advance V s a)) (fun _ _ => rfl)]
  have hstep (t : Tracked D) (ht : goes t) : lower t ≤ replicaLetterLaw.average (fun a => pay t a+lower (advance V t a)) :=
    State.lower_step V t.1 ht
  exact replicaLetterLaw.average_le (fun a => add_le_add_left
    (stopped_lower_censor replicaLetterLaw (advance V) goes early pay lower hstep n k (advance V s a)) _)
    Summable.of_finite Summable.of_finite

/-- Full-cycle payoff dominates the actual early-cut statistic with the
single lower-potential settlement. No sign of the statistic is assumed. -/
theorem signed_cut_le_complete (q : CycleLaw ReplicaReturn) (hw : ∀ u, q.weight u = prefixWeight replicaLetterLaw u.val)
    (hs : Summable (fun u => q.weight u * Real.exp (Real.log (101/100) * returnTime u)))
    (hM : q.average (fun u => Real.exp (Real.log (101/100) * returnTime u)) ≤ (startBound : ℝ))
    (hT : Summable (fun u => q.weight u * returnTime u)) (early : Tracked D → Prop) (n : ℕ) :
    (replicaLetterLaw.iid (n+1)).average (signedCut V early (n+1)) ≤
      q.average (fun u => returnGain u-(rate : ℝ)*returnTime u) := by
  have hTf : Summable (fun u => q.weight u * (returnGain u-(rate : ℝ)*returnTime u)) := by
    apply Summable.of_norm_bounded hT
    intro u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (q.nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (q.nonneg _)
    have ht := return_time_one_le u
    have hg := return_gain_bounds u
    have h0 : (0 : ℝ) ≤ (rate : ℝ) := by norm_num
    have h1 : (rate : ℝ) ≤ 1 := by norm_num
    rw [abs_le]
    constructor <;> nlinarith only [ht,hg.1,hg.2,mul_nonneg h0 (zero_le_one.trans ht),
      mul_le_mul_of_nonneg_right h1 (zero_le_one.trans ht)]
  apply lower_of_signed_arrival_bounds replicaLetterLaw _ _ q hw _ _ (Lcap D) _
    (Real.log_pos (by norm_num)) (Lcap_nonneg D) hs hM _ hTf (signedCut V (fun _ => False))
  · intro j w u hp
    have he := signed_uncut_observation V j w
    dsimp only at he
    rw [positiveCut_of_prefix V w u hp] at he
    have hh : (List.ofFn w).take u.val.length = u.val := by
      obtain ⟨tail, ht⟩ := hp
      rw [← ht,List.take_append_of_le_length le_rfl,List.take_length]
    rw [hh] at he
    let t := u.val.foldl (State.next V) (State.start D V)
    have hclosed : t.index = 0 := (closed_iff V t).mp (by
      change ClosedPrefix (u.val.foldl (State.next V) (State.start D V)).physical.full _
      rw [fold_shared V]
      exact u.property.2.1)
    have hgain : gain t = returnGain u := by unfold gain returnGain t; rw [fold_shared V]; rfl
    rw [he, show ((List.foldl (State.next V) (State.start D V) u.val).L) = 0 from L_at_empty V t hclosed,
      show gain (u.val.foldl (State.next V) (State.start D V)) = returnGain u from hgain, add_zero]
    rfl
  · intro j w hw'
    have h := signed_uncut_observation V j w
    dsimp only at h
    rw [positiveCut_of_no_return V w hw', List.take_of_length_le (by simp)] at h
    rw [h]
    let t := (List.ofFn w).foldl (State.next V) (State.start D V)
    have hg : gain t ≤ j := by
      unfold gain t
      rw [fold_shared V]
      exact_mod_cast (show (runFrom [] ((List.ofFn w).map sizeOfType)).length ≤ j from by
        simpa using shared_run_length_le [] ((List.ofFn w).map sizeOfType))
    have hl := L_le_cap t
    change gain t - (rate : ℝ)*j + t.L ≤ _
    have hr : 0 ≤ (rate : ℝ)*(j : ℝ) := by positivity
    linarith only [hg,hl,hr]
  · apply eventually_atTop.mpr
    refine ⟨n+1,fun j hj => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show n+1+k = k+n+1 by omega]
    exact signed_cut_compare V early n k

/-- Counts live outer-layer records, not the number of outer arrivals. -/
def layerRecords (xs : List CoarseAtom) : ℕ := xs.countP fun x => match x with
  | .mixed | .outerPair | .single .outerSmall | .single .outerLarge => true
  | _ => false

def referenceCensoredNet (w : Fin 22 → ReplicaType) : ℝ :=
  signedCut Archive.validated (fun s => 3 < layerRecords s.1.physical.view) 22 w

/-- The actual 22-step/3-record cutoff is a lower bound on the complete
cycle. Establishing its strict sign is a separate finite-statistic task. -/
theorem replica_censored_lower :
    ∃ q : CycleLaw ReplicaReturn,
      (∀ u, q.weight u = prefixWeight replicaLetterLaw u.val) ∧
      (replicaLetterLaw.iid 22).average referenceCensoredNet ≤
        q.average (fun u => returnGain u-(49/138 : ℝ)*returnTime u) := by
  obtain ⟨q,hw,hs,hM,hT,_,_,_⟩ := replica_reference_return
  have hM' : q.average (fun u => Real.exp (Real.log (101/100) * returnTime u)) ≤ (startBound : ℝ) := by
    convert hM using 1; norm_num
  refine ⟨q,hw,?_⟩
  have h := signed_cut_le_complete Archive.validated q hw hs hM' hT (fun s => 3 < layerRecords s.1.physical.view) 21
  have hr : (rate : ℝ) = 49/138 := by norm_num
  rw [hr] at h
  exact h

end
end BFAsymptotic.Bellman
