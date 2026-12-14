-- Finite states are indexed by Fin. Projection stores the reachable subset in a natural number.
import MSOSemantics
namespace MSO

structure Machine (X : Type) where
  size : Nat
  start : Fin size
  move : Fin size → X → Fin size
  final : Fin size → Bool

namespace Machine
variable {X Y : Type} {n : Nat}

def run (D : Machine X) : {n : Nat} → (Fin n → X) → Fin D.size → Fin D.size
  | 0, _, q => q
  | n+1, w, q => run D (fun i : Fin n => w i.succ) (D.move q (w 0))

def accepts (D : Machine X) (w : Fin n → X) := D.final (D.run w D.start) = true

def join {a b : Nat} (x : Fin a) (y : Fin b) : Fin (a*b) :=
  ⟨a*y.val+x.val, by
    have := Nat.mul_le_mul_left a y.isLt
    rw [Nat.mul_succ] at this
    omega⟩

def splitQ {a b : Nat} (x : Fin a) (y : Fin b) (q : Fin (a*b)) : Fin a × Fin b :=
  (if h : q.val % a < a then ⟨_,h⟩ else x,
   if h : q.val / a < b then ⟨_,h⟩ else y)

@[simp] theorem split_join {a b : Nat} (x u : Fin a) (y v : Fin b) :
    splitQ x y (join u v) = (u,v) := by
  simp [splitQ, join, Nat.mod_eq_of_lt u.isLt,
    Nat.mul_add_div (Nat.zero_lt_of_lt u.isLt), Nat.div_eq_of_lt u.isLt, u.isLt, v.isLt]

def comb (f : Bool → Bool → Bool) (D E : Machine X) : Machine X :=
  let dec := splitQ D.start E.start
  ⟨D.size * E.size, join D.start E.start,
   fun q a => join (D.move (dec q).1 a) (E.move (dec q).2 a),
   fun q => f (D.final (dec q).1) (E.final (dec q).2)⟩

theorem comb_run (f : Bool → Bool → Bool) (D E : Machine X) (w : Fin n → X)
    (p : Fin D.size) (q : Fin E.size) :
    (comb f D E).run w (join p q) = join (D.run w p) (E.run w q) := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    simp only [run, comb, split_join]
    exact ih (fun i => w i.succ) (D.move p (w 0)) (E.move q (w 0))

theorem comb_spec (f : Bool → Bool → Bool) (D E : Machine X) (w : Fin n → X) :
    (comb f D E).accepts w ↔ f (D.final (D.run w D.start)) (E.final (E.run w E.start)) = true := by
  unfold accepts
  rw [show (comb f D E).start = join D.start E.start from rfl, comb_run]
  simp [comb]

def subset (D : Machine X) (s : Fin D.size → Bool) : Fin (2^D.size) :=
  ⟨pack _ s, pack_lt s⟩

def imageQ (D : Machine X) (g : Y → Bool → X) (q : Nat) (a : Y) (t : Fin D.size) :=
  (List.finRange D.size).any fun p => q.testBit p.val &&
    ([false,true].any fun b => decide (D.move p (g a b) = t))

def project (D : Machine X) (g : Y → Bool → X) : Machine Y :=
  ⟨2^D.size, D.subset (fun p => decide (p = D.start)),
   fun q a => D.subset (imageQ D g q.val a),
   fun q => (List.finRange D.size).any fun p => q.val.testBit p.val && D.final p⟩

theorem project_run (D : Machine X) (g : Y → Bool → X) (w : Fin n → Y)
    (s : Fin D.size → Bool) :
    (project D g).final ((project D g).run w (D.subset s)) = true ↔
    ∃ p, s p = true ∧ ∃ b : Fin n → Bool, D.final (D.run (fun i => g (w i) (b i)) p) = true := by
  induction n generalizing s with
  | zero =>
    simp [run, project, subset]
  | succ n ih =>
    simp only [run]
    change (project D g).final ((project D g).run _ (D.subset
      (imageQ D g (pack _ s) (w 0)))) = true ↔ _
    rw [ih]
    have im (t : Fin D.size) : imageQ D g (pack _ s) (w 0) t = true ↔
        ∃ p, s p = true ∧ ∃ b, D.move p (g (w 0) b) = t := by
      simp [imageQ, Bool.exists_bool]
    simp only [im]
    constructor
    · rintro ⟨_,⟨p,h,b,rfl⟩,bs,hb⟩
      exact ⟨p,h,consEnv b bs,hb⟩
    · rintro ⟨p,h,b,hb⟩
      exact ⟨_,⟨p,h,b 0,rfl⟩,fun i => b i.succ,hb⟩

theorem project_spec (D : Machine X) (g : Y → Bool → X) (w : Fin n → Y) :
    (project D g).accepts w ↔ ∃ b : Fin n → Bool, D.accepts (fun i => g (w i) (b i)) := by
  unfold accepts
  exact (project_run D g w (fun p => decide (p = D.start))).trans (by simp)
end Machine
end MSO
