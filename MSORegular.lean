-- Regular predicates on indexed signals. Tuple projection iterates singleton projection.
import MSOBuchi
namespace MSO
open Machine
variable {U X Y : Type} {n : U → Nat} {x : (u : U) → Fin (n u) → X}
    {P Q : U → Prop}

structure Reg {U X : Type} {n : U → Nat} (x : (u : U) → Fin (n u) → X)
    (P : U → Prop) where
  D : Machine X
  spec : ∀ u, D.accepts (x u) ↔ P u

namespace Reg
def changeP (a : Reg x P) (h : ∀ u, P u ↔ Q u) : Reg x Q :=
  ⟨a.D,fun u => (a.spec u).trans (h u)⟩

def neg (a : Reg x P) : Reg x (fun u => ¬P u) :=
  ⟨comb (fun p _ => !p) a.D (hit fun _ => false),by
    intro u
    rw [comb_spec,← a.spec]
    simp [accepts]⟩

def conj (a : Reg x P) (b : Reg x Q) : Reg x (fun u => P u ∧ Q u) :=
  ⟨comb (· && ·) a.D b.D,by
    intro u
    rw [comb_spec,← a.spec,← b.spec,Bool.and_eq_true]
    rfl⟩

def disj (a : Reg x P) (b : Reg x Q) : Reg x (fun u => P u ∨ Q u) :=
  ⟨comb (· || ·) a.D b.D,by
    intro u
    rw [comb_spec,← a.spec,← b.spec,Bool.or_eq_true]
    rfl⟩

def empty (x : (u : U) → Fin (n u) → X) : Reg x (fun _ => False) :=
  ⟨hit fun _ => false,by intro u; rw [hit_spec]; simp⟩

def someOf {C : Type} {R : C → U → Prop} (l : List C) (a : ∀ c, Reg x (R c)) :
    Reg x (fun u => ∃ c ∈ l, R c u) :=
  match l with
  | [] => (empty x).changeP (by simp)
  | c::cs => ((a c).disj (someOf cs a)).changeP (by simp)

def every {C : Type} {R : C → U → Prop} (l : List C) (a : ∀ c, Reg x (R c)) :
    Reg x (fun u => ∀ c ∈ l, R c u) :=
  (someOf (R := fun c u => ¬R c u) l (fun c => (a c).neg)).neg.changeP (by simp)

def exPos {R : (u : U) → Fin (n u) → Prop}
    (a : Reg (n := fun u : Sigma fun u => Fin (n u) => n u.1)
      (fun u i => (x u.1 i,decide (u.2 = i))) (fun u => R u.1 u.2)) :
    Reg x (fun u => ∃ i, R u i) :=
  ⟨project (comb (· && ·) (single Prod.snd) a.D) Prod.mk,by
    intro u
    rw [project_spec]
    simp only [comb_spec,Bool.and_eq_true]
    have eq (b : Fin (n u) → Bool) :
        (single Prod.snd : Machine (X × Bool)).final
          ((single Prod.snd).run (fun i => (x u i,b i)) (single Prod.snd).start) = true ↔
          ∃ j, ∀ i, b i = decide (j = i) := single_spec _ _
    simp only [eq]
    constructor
    · rintro ⟨b,⟨j,h⟩,hb⟩
      rw [funext h] at hb
      exact ⟨j,(a.spec ⟨u,j⟩).mp hb⟩
    · rintro ⟨j,h⟩
      exact ⟨_,⟨j,fun _ => rfl⟩,(a.spec ⟨u,j⟩).mpr h⟩⟩

def pull (D : Machine Y) (g : X → Y) : Machine X :=
  ⟨D.size,D.start,fun q a => D.move q (g a),D.final⟩

theorem pull_spec (D : Machine Y) (g : X → Y) {m : Nat} (w : Fin m → X) :
    (pull D g).accepts w ↔ D.accepts (fun i => g (w i)) := by
  suffices ∀ q : Fin D.size, (pull D g).run w q = D.run (fun i => g (w i)) q by
    unfold accepts
    rw [show (pull D g).start = D.start from rfl,this]
    rfl
  induction m with
  | zero => intro; rfl
  | succ m ih => intro q; simp only [run]; exact ih _ _

abbrev Ext (n : U → Nat) (d : Nat) := Sigma fun u => Fin d → Fin (n u)
def extend (x : (u : U) → Fin (n u) → X) (d : Nat) (u : Ext n d) (i : Fin (n u.1)) :=
  (x u.1 i,fun j => decide (u.2 j = i))

def exTuple : (d : Nat) → {U X : Type} → {n : U → Nat} → {x : (u : U) → Fin (n u) → X} → {R : (u : U) → (Fin d → Fin (n u)) → Prop} →
    Reg (extend x d) (fun u => R u.1 u.2) → Reg x (fun u => ∃ t, R u t)
  | 0,_,_,n,x,R,a =>
    ⟨pull a.D (fun y => (y, fun _ => false)),by
      intro u
      rw [pull_spec]
      let t : Fin 0 → Fin (n u) := Fin.elim0
      have h : (fun i => (x u i,fun _ : Fin 0 => false)) = extend x 0 ⟨u,t⟩ := by
        funext i; refine Prod.ext rfl ?_; funext j; exact Fin.elim0 j
      rw [h,a.spec]
      exact ⟨fun h => ⟨t,h⟩,by
        rintro ⟨s,hs⟩
        have e : s = t := by funext i; exact Fin.elim0 i
        exact e ▸ hs⟩⟩
  | d+1,_,X,n,x,R,a =>
    let V := Sigma fun u => Fin (n u)
    let m := fun v : V => n v.1
    let y := fun (v : V) (i : Fin (m v)) => (x v.1 i,decide (v.2 = i))
    let g := fun z : (X × Bool) × (Fin d → Bool) => (z.1.1,consEnv z.1.2 z.2)
    let T := fun (v : V) (t : Fin d → Fin (m v)) => R v.1 (consEnv v.2 t)
    let b : Reg (extend y d) (fun u => T u.1 u.2) :=
      ⟨pull a.D g,by
        rintro ⟨⟨u,j⟩,t⟩
        rw [pull_spec]
        have e : (fun i => g (extend y d ⟨⟨u,j⟩,t⟩ i)) =
            extend x (d+1) ⟨u,consEnv j t⟩ := by
          funext i; refine Prod.ext rfl ?_; funext k
          rcases k with ⟨_|k,_⟩ <;> rfl
        rw [e]; exact a.spec _⟩
    (exPos (x := x) (R := fun u i => ∃ t, R u (consEnv i t))
      (exTuple (x := y) d (R := T) b)).changeP (by
        intro u
        constructor
        · rintro ⟨i,t,h⟩; exact ⟨_,h⟩
        · rintro ⟨t,h⟩
          have e : consEnv (t 0) (fun i => t i.succ) = t := by
            funext j; rcases j with ⟨_|j,_⟩ <;> rfl
          exact ⟨t 0,fun i => t i.succ,by rw [e]; exact h⟩)
end Reg
end MSO
