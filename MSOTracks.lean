-- A context records the input letter and any extra tracks already introduced by projection.
import MSORegular
import MSOView
namespace MSO
variable {A B U X : Type} {d k : Nat}

structure Context (A U X : Type) where
  w : U → List A
  x : (u : U) → Fin (w u).length → X
  letter : X → A
  ok : ∀ u i, letter (x u i) = (w u).get i

namespace Context
variable (C : Context A U X)

abbrev Tup (d : Nat) (u : U) := Fin d → Fin (C.w u).length
abbrev More (d : Nat) := Reg.Ext (fun u => (C.w u).length) d

def add (d : Nat) : Context A (C.More d) (X × (Fin d → Bool)) :=
  ⟨fun u => C.w u.1,Reg.extend C.x d,fun x => C.letter x.1,fun u i => C.ok u.1 i⟩

structure Var (d : Nat) where
  val : ∀ u, C.Tup d u
  bits : X → Fin d → Bool
  spec : ∀ u i j, bits (C.x u i) j = decide (val u j = i)

def fresh (d : Nat) : (C.add d).Var d :=
  ⟨fun u => u.2,Prod.snd,fun _ _ _ => rfl⟩

variable {C}
def Var.up (v : C.Var d) (k : Nat) : (C.add k).Var d :=
  ⟨fun u => v.val u.1,fun x => v.bits x.1,fun u => v.spec u.1⟩

def Var.pair (v z : C.Var d) : C.Var (d+d) :=
  ⟨fun u => pairEnv (v.val u) (z.val u),fun x => pairEnv (v.bits x) (z.bits x),by
    intro u i j
    unfold pairEnv
    split
    · exact v.spec _ _ _
    · exact z.spec _ _ _⟩

def formula [DecidableEq A] (v : C.Var d) (p : Form A d 0) :
    Reg C.x (fun u => p.eval (C.w u) (v.val u) emptySO) :=
  let g := fun x => (C.letter x,v.bits x,fun i : Fin 0 => Fin.elim0 (α := Bool) i)
  ⟨Reg.pull p.machine g,by
    intro u
    rw [Reg.pull_spec]
    have e : (fun i => g (C.x u i)) = marked (C.w u) (v.val u) emptySOB := by
      funext i
      exact Prod.ext (C.ok u i) (Prod.ext (funext (v.spec u i)) (by funext j; exact Fin.elim0 j))
    rw [e,Form.machine_spec]
    exact iff_of_eq (congrArg (fun s => p.eval (C.w u) (v.val u) s)
      (by funext j; exact Fin.elim0 j))⟩

variable [DecidableEq A] (I : MSOInterp A B d)

def live (c : Fin I.copies) (v : C.Var d) :
    Reg C.x (fun u => I.isLive (C.w u) (c,v.val u)) := formula v (I.dom c)
def lt (c e : Fin I.copies) (v z : C.Var d) :
    Reg C.x (fun u => I.isLt (C.w u) (c,v.val u) (e,z.val u)) :=
  formula (v.pair z) (I.ord c e)

def existsElem (C : Context A U X)
    {P : (u : U) → Elem I.copies d (C.w u).length → Prop}
    (body : ∀ c : Fin I.copies, Reg (C.add d).x (fun u => P u.1 (c,u.2))) :
    Reg C.x (fun u => ∃ e, I.isLive (C.w u) e ∧ P u e) :=
  let R := fun (c : Fin I.copies) (u : U) => ∃ t,
    I.isLive (C.w u) (c,t) ∧ P u (c,t)
  (Reg.someOf (R := R) (List.finRange I.copies) (fun c =>
    Reg.exTuple d (x := C.x) (R := fun u t => I.isLive (C.w u) (c,t) ∧ P u (c,t))
      ((live I c (C.fresh d)).conj (body c)))).changeP (by
        intro u; simp [R,Prod.exists])

def earlier (c : Fin I.copies) (v : C.Var d) :
    Reg C.x (fun u => ∃ e, I.isLive (C.w u) e ∧ I.isLt (C.w u) e (c,v.val u)) :=
  existsElem I C (P := fun u e => I.isLt (C.w u) e (c,v.val u))
    (fun a => lt I a c (C.fresh d) (v.up d))

def between (c b : Fin I.copies) (v z : C.Var d) :
    Reg C.x (fun u => ∃ e, I.isLive (C.w u) e ∧
      I.isLt (C.w u) (c,v.val u) e ∧ I.isLt (C.w u) e (b,z.val u)) :=
  existsElem I C (P := fun u e =>
      I.isLt (C.w u) (c,v.val u) e ∧ I.isLt (C.w u) e (b,z.val u))
    (fun a => (lt I c a (v.up d) (C.fresh d)).conj (lt I a b (C.fresh d) (z.up d)))
end Context
end MSO
