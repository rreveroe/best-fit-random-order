import BFAsymptotic.NodeTable

namespace BFAsymptotic.ExactNode
open TierKey

/-- All possible decoder outputs and constructed live triples fit this
encoding. No injectivity claim is made for arbitrary integer offsets. -/
def keyEncodable : TierKey → Prop
  | .triple z => -64 ≤ z ∧ z < 64
  | _ => True

theorem key_code_lt (b : TierKey) : keyCode b + 1 < 2048 := by
  cases b with
  | triple z =>
    have h := Nat.mod_lt (z+64).toNat (by decide : 0 < 128)
    change (z+64).toNat % 128 + 1 < 2048
    omega
  | mixed i => have h := i.isLt; change 128+i.val+1 < 2048; omega
  | innerPair i j => have h := i.isLt; have hj := j.isLt; change 384+4*i.val+j.val+1 < 2048; omega
  | outerPair i => have h := i.isLt; change 400+i.val+1 < 2048; omega
  | single a =>
    cases a with
    | large i => have h := i.isLt; change 916+i.val+1 < 2048; omega
    | small a => cases a with
      | inner i => have h := i.isLt; change 656+i.val+1 < 2048; omega
      | outer i => have h := i.isLt; change 660+i.val+1 < 2048; omega

private theorem fin_ofNat_val {n : ℕ} [NeZero n] (a : Fin n) : Fin.ofNat n a.val = a := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt a.isLt

theorem decode_key_code (b : TierKey) (hb : keyEncodable b) : decodeTierKey (keyCode b) = b := by
  cases b with
  | triple z =>
    have h₀ : -64 ≤ z := hb.1
    have h₁ : z < 64 := hb.2
    have he : (Int.ofNat ((z+64).toNat)) = z+64 := Int.toNat_of_nonneg (by omega)
    have h : (z+64).toNat < 128 := by omega
    simp only [keyCode,Nat.mod_eq_of_lt h,decodeTierKey,if_pos h]
    congr 1
    omega
  | mixed i =>
    have h := i.isLt
    have e : 128+i.val-128 = i.val := by omega
    simp only [keyCode,decodeTierKey,if_neg (show ¬128+i.val < 128 by omega),if_pos (show 128+i.val < 384 by omega),e,fin_ofNat_val]
  | innerPair i j =>
    have hi := i.isLt
    have hj := j.isLt
    let x := 384+4*i.val+j.val
    have he : x-384 = 4*i.val+j.val := by dsimp [x]; omega
    have hd : (x-384)/4 = i.val := by rw [he]; omega
    have hm : (x-384)%4 = j.val := by rw [he]; omega
    change decodeTierKey x = _
    rw [decodeTierKey,if_neg (by dsimp [x]; omega),if_neg (by dsimp [x]; omega),if_pos (by dsimp [x]; omega),hd,hm,
      fin_ofNat_val,fin_ofNat_val]
  | outerPair i =>
    have hi := i.isLt
    have he : 400+i.val-400 = i.val := by omega
    change decodeTierKey (400+i.val) = _
    rw [decodeTierKey,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),he,fin_ofNat_val]
  | single a =>
    cases a with
    | large i =>
      have hi := i.isLt
      have he : 916+i.val-916 = i.val := by omega
      change decodeTierKey (916+i.val) = _
      rw [decodeTierKey,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),he,fin_ofNat_val]
    | small a =>
      cases a with
      | inner i =>
        have hi := i.isLt
        have he : 656+i.val-656 = i.val := by omega
        change decodeTierKey (656+i.val) = _
        rw [decodeTierKey,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),he,fin_ofNat_val]
      | outer i =>
        have hi := i.isLt
        have he : 660+i.val-660 = i.val := by omega
        change decodeTierKey (660+i.val) = _
        rw [decodeTierKey,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),he,fin_ofNat_val]

theorem decoder_key_encodable (v : ℕ) : keyEncodable (decodeTierKey v) := by
  unfold decodeTierKey
  split
  · change -64 ≤ (v:ℤ)-64 ∧ (v:ℤ)-64 < 64
    omega
  · repeat' first | exact True.intro | split

theorem decoder_stock_encodable (n v : ℕ) : ∀ b ∈ unpackTierStock n v, keyEncodable b := by
  induction n generalizing v with
  | zero => simp [unpackTierStock]
  | succ n ih =>
    rw [unpackTierStock]
    split
    · simp
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hh
      · exact decoder_key_encodable _
      · exact ih _ _ hh

def packTierStock : List TierKey → ℕ
  | [] => 0
  | b::u => keyCode b+1+2048*packTierStock u

theorem unpack_pack_stock (u : List TierKey) (n : ℕ) (hn : u.length ≤ n) (hu : ∀ b ∈ u, keyEncodable b) :
    unpackTierStock n (packTierStock u) = u := by
  induction u generalizing n with
  | nil => cases n <;> rfl
  | cons b u ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have h₁ := key_code_lt b
      have h₂ : keyCode b+1+2048*packTierStock u ≠ 0 := by omega
      have hm : (keyCode b+1+2048*packTierStock u)%2048 = keyCode b+1 := by
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h₁]
      rw [packTierStock,unpackTierStock,if_neg h₂,hm,Nat.add_sub_cancel,decode_key_code b (hu b (by simp)),
        Nat.add_mul_div_left _ _ (by decide : 0 < 2048), Nat.div_eq_of_lt h₁,zero_add]
      exact congrArg (List.cons b) (ih n (by simpa using hn) (fun a ha => hu a (by simp [ha])))

private theorem inner_offset_bounds (j : Fin 4) : -2 ≤ innerOffset j ∧ innerOffset j ≤ 6 := by
  revert j; decide +kernel

private theorem after_encodable (b : TierKey) (a : LayerLetter) :
    ∀ z ∈ (after b a).toList, keyEncodable z := by
  have hm (i : Fin 256) (a : SmallType) : ∀ z ∈ (mixedKey i a).toList, keyEncodable z := by
    intro z hz
    cases a with
    | inner j =>
      have e : z = .mixed i := List.mem_singleton.mp hz
      subst z; trivial
    | outer j =>
      change z ∈ (if j ≤ i then some (TierKey.mixed i) else none).toList at hz
      split at hz
      · have e : z = .mixed i := List.mem_singleton.mp hz
        subst z; trivial
      · simp at hz
  cases b with
  | single b =>
    cases b with
    | large i => cases a with | large _ => simp [after] | small a => exact hm i a
    | small b =>
      cases a with
      | large i => exact hm i b
      | small a =>
        intro z hz
        have e : z = pairKey b a := List.mem_singleton.mp hz
        subst z
        cases a <;> cases b <;> trivial
  | innerPair i j =>
    cases a with
    | large _ => simp [after]
    | small a =>
      cases a with
      | outer _ => simp [after]
      | inner k =>
        intro z hz
        dsimp only [after] at hz
        split at hz
        · have e : z = .triple (-(innerOffset i+innerOffset j+innerOffset k)) := List.mem_singleton.mp hz
          subst z
          have ha := inner_offset_bounds i
          have hb := inner_offset_bounds j
          have hc := inner_offset_bounds k
          change -64 ≤ -(innerOffset i+innerOffset j+innerOffset k) ∧ -(innerOffset i+innerOffset j+innerOffset k) < 64
          omega
        · simp at hz
  | _ => simp [after]

theorem eval_encodable (a : LayerLetter) (u : List TierKey) (hu : ∀ b ∈ u, keyEncodable b) :
    ∀ b ∈ (eval a u).1, keyEncodable b := by
  unfold eval
  split
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · trivial
    · exact hu b hb
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hu b (List.mem_of_mem_erase hb)
    · exact after_encodable _ _ b hb

theorem canonical_encodable (u : List TierKey) (hu : ∀ b ∈ u, keyEncodable b) :
    ∀ b ∈ canonical u, keyEncodable b :=
  fun b hb => hu b ((Multiset.coe_eq_coe.mp (canonical_bag u)).mem_iff.mp hb)

theorem sealed_encodable (limit : ℕ) (s : NodeStock) (hu : ∀ b ∈ s.1, keyEncodable b) :
    ∀ b ∈ (sealStock limit s).1, keyEncodable b := by
  unfold sealStock
  split
  · apply canonical_encodable
    intro b hb
    obtain ⟨u,hu',rfl⟩ := List.mem_map.mp hb
    cases u with
    | triple z => exact hu (.triple z) hu'
    | single a =>
      cases a with
      | large i => exact True.intro
      | small s => cases s <;> exact True.intro
    | _ => exact True.intro
  · exact hu

end BFAsymptotic.ExactNode
