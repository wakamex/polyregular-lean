-- Non-vacuity witness for MSOStatement.lean:
-- Squaring (w repeated |w| times over Bool) as a 2-dimensional copy-free
-- (copies = 1) string-to-string MSO interpretation.
import MSOStatement

namespace MSO

/-- Squaring on `List Bool`: repeat `w` once for each letter in `w`. -/
def squaringFn (w : List Bool) : List Bool :=
  (List.replicate w.length w).flatten

/-- 2-dimensional MSO interpretation for squaring (`copies = 1`).
    Each pair `(x0, x1)` of input positions represents letter `x1` in copy `x0`,
    ordered lexicographically: `(x0, x1) < (y0, y1) ↔ x0 < y0 ∨ (x0 = y0 ∧ x1 < y1)`. -/
def msoSquaring : MSOInterp Bool Bool 2 where
  copies := 1
  dom := fun _ => .top
  lab := fun _ b => .label b ⟨1, by omega⟩
  ord := fun _ _ =>
    Form.or (.lt ⟨0, by omega⟩ ⟨2, by omega⟩)
      (Form.and (.eq ⟨0, by omega⟩ ⟨2, by omega⟩) (.lt ⟨1, by omega⟩ ⟨3, by omega⟩))

private theorem eval_top {A : Type} {fo so : Nat} (w : List A) (ρ σ) :
    (Form.top (A := A) (fo := fo) (so := so)).eval w ρ σ := fun h => h

private theorem eval_or_iff {A : Type} {fo so : Nat} (w : List A) (ρ σ)
    (φ ψ : Form A fo so) :
    (Form.or φ ψ).eval w ρ σ ↔ φ.eval w ρ σ ∨ ψ.eval w ρ σ := by
  change ((φ.eval w ρ σ → False) → ψ.eval w ρ σ) ↔ φ.eval w ρ σ ∨ ψ.eval w ρ σ
  constructor
  · intro h
    by_cases hφ : φ.eval w ρ σ
    · exact .inl hφ
    · exact .inr (h hφ)
  · intro h hnot
    rcases h with hφ | hψ
    · exact False.elim (hnot hφ)
    · exact hψ

private theorem eval_and_iff {A : Type} {fo so : Nat} (w : List A) (ρ σ)
    (φ ψ : Form A fo so) :
    (Form.and φ ψ).eval w ρ σ ↔ φ.eval w ρ σ ∧ ψ.eval w ρ σ := by
  change ((φ.eval w ρ σ → (ψ.eval w ρ σ → False)) → False) ↔ φ.eval w ρ σ ∧ ψ.eval w ρ σ
  constructor
  · intro h
    constructor
    · by_cases hφ : φ.eval w ρ σ
      · exact hφ
      · exact False.elim (h (fun h1 _ => hφ h1))
    · by_cases hψ : ψ.eval w ρ σ
      · exact hψ
      · exact False.elim (h (fun _ h2 => hψ h2))
  · intro ⟨hφ, hψ⟩ h
    exact h hφ hψ

private theorem squaring_isLt_iff (w : List Bool) (e1 e2 : Elem msoSquaring.copies 2 w.length) :
    msoSquaring.isLt w e1 e2 ↔
      (e1.2 ⟨0, by omega⟩).val < (e2.2 ⟨0, by omega⟩).val ∨
      ((e1.2 ⟨0, by omega⟩).val = (e2.2 ⟨0, by omega⟩).val ∧
       (e1.2 ⟨1, by omega⟩).val < (e2.2 ⟨1, by omega⟩).val) := by
  unfold MSOInterp.isLt
  change (Form.or (.lt ⟨0, by omega⟩ ⟨2, by omega⟩)
      (Form.and (.eq ⟨0, by omega⟩ ⟨2, by omega⟩) (.lt ⟨1, by omega⟩ ⟨3, by omega⟩))).eval
      w (pairEnv e1.2 e2.2) emptySO ↔ _
  rw [eval_or_iff, eval_and_iff]
  simp only [Form.eval, pairEnv, Fin.ext_iff]
  rfl

theorem msoSquaring_valid : msoSquaring.Valid [false, true] where
  label_unique := by
    intro w e _
    refine ⟨w[(e.2 ⟨1, by omega⟩).val]'(e.2 ⟨1, by omega⟩).isLt, ?_, ?_, ?_⟩
    · cases w[(e.2 ⟨1, by omega⟩).val]'(e.2 ⟨1, by omega⟩).isLt <;> simp
    · rfl
    · intro b' hb'; exact hb'.symm
  ord_irrefl := by
    intro w e _ h
    rw [squaring_isLt_iff] at h
    omega
  ord_trans := by
    intro w e1 e2 e3 _ _ _ h12 h23
    rw [squaring_isLt_iff] at h12 h23 ⊢
    omega
  ord_total := by
    intro w e1 e2 _ _ hne
    rw [squaring_isLt_iff, squaring_isLt_iff]
    by_cases h0 : (e1.2 ⟨0, by omega⟩).val = (e2.2 ⟨0, by omega⟩).val
    · by_cases h1 : (e1.2 ⟨1, by omega⟩).val = (e2.2 ⟨1, by omega⟩).val
      · exfalso; apply hne
        cases e1 with | mk c1 t1 =>
        cases e2 with | mk c2 t2 =>
        have hc : c1 = c2 := Fin.ext (by
          have h1c := c1.isLt; have h2c := c2.isLt
          change c1.val < 1 at h1c; change c2.val < 1 at h2c; omega)
        have ht : t1 = t2 := by
          funext i
          match i with
          | ⟨0, _⟩ => exact Fin.ext h0
          | ⟨1, _⟩ => exact Fin.ext h1
        rw [hc, ht]
      · omega
    · omega

private theorem flatten_replicate_length {α : Type} (k : Nat) (w : List α) :
    (List.replicate k w).flatten.length = k * w.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm]

private theorem flatten_replicate_getElem {α : Type} (k : Nat) (w : List α)
    (i : Nat) (hi : i < (List.replicate k w).flatten.length) :
    (List.replicate k w).flatten[i]'hi =
      w[i % w.length]'(by
        have hlen : (List.replicate k w).flatten.length = k * w.length :=
          flatten_replicate_length k w
        have hpos : 0 < w.length := by
          by_cases hw : w.length = 0
          · rw [hlen, hw, Nat.mul_zero] at hi; omega
          · omega
        exact Nat.mod_lt i hpos) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    have hlen : (List.replicate (k + 1) w).flatten.length = w.length + k * w.length := by
      rw [flatten_replicate_length, Nat.succ_mul, Nat.add_comm]
    simp only [List.replicate_succ, List.flatten_cons]
    by_cases hlt : i < w.length
    · rw [List.getElem_append_left hlt]
      congr 1
      exact (Nat.mod_eq_of_lt hlt).symm
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      have hi' : i - w.length < (List.replicate k w).flatten.length := by
        rw [flatten_replicate_length]; omega
      rw [ih (i - w.length) hi']
      congr 1
      have hge : w.length ≤ i := Nat.le_of_not_lt hlt
      have hsub : (i - w.length) + w.length = i := Nat.sub_add_cancel hge
      rw [← Nat.add_mod_right (i - w.length) w.length, hsub]

theorem msoSquaring_represents : msoSquaring.Represents squaringFn := by
  intro w
  have hlen : (squaringFn w).length = w.length * w.length :=
    flatten_replicate_length w.length w
  have hpos_of : ∀ i : Fin (squaringFn w).length, 0 < w.length := by
    intro i
    have hi : i.val < w.length * w.length := hlen ▸ i.isLt
    by_cases hw : w.length = 0
    · rw [hw] at hi; omega
    · omega
  let posOf : Fin (squaringFn w).length → Elem msoSquaring.copies 2 w.length := fun i =>
    (⟨0, by decide⟩, fun j =>
      if j.val = 0 then
        ⟨i.val / w.length, by
          have hi : i.val < w.length * w.length := hlen ▸ i.isLt
          exact Nat.div_lt_of_lt_mul hi⟩
      else
        ⟨i.val % w.length, Nat.mod_lt i.val (hpos_of i)⟩)
  refine ⟨posOf, ?_, ?_, ?_, ?_⟩
  · intro i; exact eval_top w _ _
  · intro e _
    have h0 := (e.2 ⟨0, by omega⟩).isLt
    have h1 := (e.2 ⟨1, by omega⟩).isLt
    let idx := (e.2 ⟨0, by omega⟩).val * w.length + (e.2 ⟨1, by omega⟩).val
    have hidx : idx < (squaringFn w).length := by
      rw [hlen]
      have h1' : (e.2 ⟨0, by omega⟩).val + 1 ≤ w.length := h0
      have hmul := Nat.mul_le_mul_right w.length h1'
      rw [Nat.succ_mul] at hmul
      omega
    refine ⟨⟨idx, hidx⟩, ?_⟩
    cases e with | mk c t =>
    have hc : (⟨0, by decide⟩ : Fin msoSquaring.copies) = c := by
      apply Fin.ext
      have hc' : c.val < 1 := c.isLt
      change 0 = c.val
      omega
    have ht : (posOf ⟨idx, hidx⟩).2 = t := by
      funext j
      have hwpos : 0 < w.length := by omega
      match j with
      | ⟨0, _⟩ =>
        apply Fin.ext
        simp only [posOf, idx, ↓reduceIte]
        rw [Nat.mul_comm, Nat.mul_add_div hwpos, Nat.div_eq_of_lt h1, Nat.add_zero]
      | ⟨1, _⟩ =>
        apply Fin.ext
        simp only [posOf, idx, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
    exact Prod.ext hc ht
  · intro i j
    rw [squaring_isLt_iff]
    simp only [posOf, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    have hw : 0 < w.length := hpos_of i
    have hi_eq := (Nat.div_add_mod i.val w.length).symm
    have hj_eq := (Nat.div_add_mod j.val w.length).symm
    have hmi := Nat.mod_lt i.val hw
    have hmj := Nat.mod_lt j.val hw
    constructor
    · intro hij
      by_cases hq : i.val / w.length < j.val / w.length
      · exact .inl hq
      · by_cases heq : i.val / w.length = j.val / w.length
        · refine .inr ⟨heq, ?_⟩
          rw [heq] at hi_eq
          omega
        · exfalso
          have hgt : j.val / w.length + 1 ≤ i.val / w.length := by omega
          have hmul := Nat.mul_le_mul_left w.length hgt
          rw [Nat.mul_succ] at hmul
          omega
    · intro h
      rcases h with hlt | ⟨heq, hlt⟩
      · have hle : i.val / w.length + 1 ≤ j.val / w.length := hlt
        have hmul := Nat.mul_le_mul_left w.length hle
        rw [Nat.mul_succ] at hmul
        omega
      · rw [heq] at hi_eq
        omega
  · intro i b
    unfold MSOInterp.hasLabel msoSquaring Form.eval
    simp only [posOf, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
    unfold squaringFn
    rw [flatten_replicate_getElem]

#print axioms msoSquaring_valid
#print axioms msoSquaring_represents

end MSO
