-- One hit, two strictly ordered hits, and singleton tracks.
import MSOMachine
namespace MSO.Machine
variable {X : Type} {n : Nat}

def hit (p : X → Bool) : Machine X :=
  ⟨2,0,fun q x => if p x then 1 else q, fun q => decide (q.val = 1)⟩

theorem hit_spec (p : X → Bool) (w : Fin n → X) :
    (hit p).accepts w ↔ ∃ i, p (w i) = true := by
  suffices ∀ q : Fin 2, ((hit p).run w q).val = 1 ↔
      q.val = 1 ∨ ∃ i, p (w i) = true by
    unfold accepts
    exact decide_eq_true_iff.trans ((this 0).trans (by simp))
  induction n with
  | zero => simp [run]
  | succ n ih =>
    intro q
    simp only [run, Fin.exists_fin_succ]
    refine (ih (fun i => w i.succ) _).trans ?_
    cases h : p (w 0) <;> simp [hit,h]

def before (p r : X → Bool) : Machine X :=
  ⟨3,0,fun q x => if q.val = 2 ∨ (q.val = 1 ∧ r x) then 2
    else if q.val = 1 ∨ p x then 1 else 0, fun q => decide (q.val = 2)⟩

theorem before_spec (p r : X → Bool) (w : Fin n → X) :
    (before p r).accepts w ↔ ∃ i j, i.val < j.val ∧ p (w i) = true ∧ r (w j) = true := by
  suffices ∀ q : Fin 3, ((before p r).run w q).val = 2 ↔
      q.val = 2 ∨ (q.val = 1 ∧ ∃ i, r (w i) = true) ∨
      ∃ i j, i.val < j.val ∧ p (w i) = true ∧ r (w j) = true by
    unfold accepts
    exact decide_eq_true_iff.trans ((this 0).trans (by simp))
  induction n with
  | zero => simp [run]
  | succ n ih =>
    intro q
    simp only [run, Fin.exists_fin_succ]
    refine (ih (fun i => w i.succ) _).trans ?_
    simp [before, ← exists_and_left]
    generalize (∃ i j : Fin n, i.val < j.val ∧ p (w i.succ) = true ∧ r (w j.succ) = true) = P
    generalize hQ : (∃ i : Fin n, r (w i.succ) = true) = Q
    split <;> (try split) <;> simp <;> grind

def single (p : X → Bool) := comb (fun x y => x && !y) (hit p) (before p p)

theorem single_spec (p : X → Bool) (w : Fin n → X) :
    (single p).accepts w ↔ ∃ i, ∀ j, p (w j) = decide (i = j) := by
  rw [single, comb_spec]
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true]
  change (hit p).accepts w ∧ ¬(before p p).accepts w ↔ _
  rw [hit_spec,before_spec]
  constructor
  · rintro ⟨⟨i,hi⟩,h⟩
    refine ⟨i,fun j => ?_⟩
    by_cases e : i = j
    · subst j; simp [hi]
    simp [e]
    apply Bool.eq_false_iff.mpr
    intro hj
    rcases Nat.lt_trichotomy i.val j.val with l|l|l
    · exact h ⟨i,j,l,hi,hj⟩
    · exact e (Fin.ext l)
    exact h ⟨j,i,l,hj,hi⟩
  · rintro ⟨i,h⟩
    simp [h]
end MSO.Machine
