-- Header checks and marked formulas for live elements, labels, and order queries.
import MSOMarks
namespace MSO
open Words (Slot Test)
variable {A B : Type} {d : Nat} {P Q : Input A d → Prop}

structure Query (P : Input A d → Prop) where
  device : Calc A Bool
  spec : ∀ u, device.read u = true ↔ P u

namespace Query
def ofReg (a : Reg (signal A d).x P) : Query P :=
  ⟨⟨a.D.size,fun _ => a.D.start,a.D.move,a.D.final⟩,by
    intro u
    have eq {n : Nat} (w : Fin n → Symbol A) (q : Fin a.D.size) :
        (Calc.base (⟨a.D.size,fun _ => a.D.start,a.D.move,a.D.final⟩ : Calc A Bool)).run w q =
        a.D.run w q := by
      induction n generalizing q with
      | zero => rfl
      | succ n ih => simp only [Machine.run]; exact ih _ _
    unfold Calc.read
    simp only [eq]
    exact a.spec u⟩
def changeP (a : Query P) (h : ∀ u, P u ↔ Q u) : Query Q :=
  ⟨a.device,fun u => (a.spec u).trans (h u)⟩
def conj (a : Query P) (b : Query Q) : Query (fun u => P u ∧ Q u) :=
  ⟨a.device.zip (· && ·) b.device,by simp [a.spec,b.spec]⟩
def disj (a : Query P) (b : Query Q) : Query (fun u => P u ∨ Q u) :=
  ⟨a.device.zip (· || ·) b.device,by simp [a.spec,b.spec]⟩
def neg (a : Query P) : Query (fun u => ¬P u) :=
  ⟨a.device.map (!·),by intro u; simp [← a.spec]⟩
def someOf {C : Type} {R : C → Input A d → Prop} (l : List C) (a : ∀ c, Query (R c)) :
    Query (fun u => ∃ c ∈ l, R c u) :=
  match l with
  | [] => ⟨Calc.tags (fun _ => false),by simp⟩
  | c::cs => ((a c).disj (someOf cs a)).changeP (by simp)

def anyFin {n : Nat} {R : Fin n → Input A d → Prop} (a : ∀ c, Query (R c)) :
    Query (fun u => ∃ c, R c u) :=
  (someOf (List.finRange n) a).changeP (by simp)

def headQ (r : Bool) (c n : Nat) :
    Query (fun u : Input A d => (pick r u.2).tag = c ∧ (pick r u.2).coords.length = n) :=
  ⟨Calc.tags (header r c n),by simp⟩

def orig (r : Bool) (c : Nat) :
    Query (fun u : Input A d => pick r u.2 = origin c d) :=
  (headQ r c 0).changeP (by
    intro u; generalize pick r u.2 = s; cases s; simp [origin])

def two : Query (fun u : Input A d => ∃ s t, u.2 = .two s t) :=
  ⟨Calc.tags (fun l => decide (l.length = 4)),by
    rintro ⟨w,t⟩; cases t <;> simp [Test.tags]⟩
end Query

namespace MSOInterp
variable [DecidableEq A] (I : MSOInterp A B d)
abbrev El (w : List (List A)) := Elem I.copies d w.flatten.length

def First (R : ∀ w, I.El w → Prop) (u : Input A d) :=
  ∃ e, pick false u.2 = slot u.1 e ∧ I.isLive u.1.flatten e ∧ R u.1 e

def firstQ (R : ∀ w, I.El w → Prop)
    (a : ∀ c : Fin I.copies, Reg ((signal A d).add d).x (fun u => R u.1.1 (c,u.2))) :
    Query (I.First R) :=
  let F := fun (c : Fin I.copies) (u : Input A d) => ∃ p,
    aligned u.1 u.2 0 p ∧ I.isLive u.1.flatten (c,p) ∧ R u.1 (c,p)
  let H := fun (c : Fin I.copies) (u : Input A d) =>
    ((pick false u.2).tag = c.val ∧ (pick false u.2).coords.length = d) ∧ F c u
  (Query.anyFin (R := H) (fun c => (Query.headQ false c.val d).conj
    (Query.ofReg (P := F c) (Reg.exTuple d (x := (signal A d).x)
      (R := fun u p => aligned u.1 u.2 0 p ∧ I.isLive u.1.flatten (c,p) ∧ R u.1 (c,p))
      ((matchOne A d 0).conj ((Context.live I c ((signal A d).fresh d)).conj (a c))))))).changeP
    (by
      intro u
      constructor
      · rintro ⟨c,h,p,m,l,r⟩
        exact ⟨(c,p),(aligned_slot _ _ false c p (by simp)).mp ⟨h,m⟩,l,r⟩
      · rintro ⟨⟨c,p⟩,e,l,r⟩
        obtain ⟨h,m⟩ := (aligned_slot _ _ false c p (by simp)).mpr e
        exact ⟨c,h,p,m,l,r⟩)

def active := I.firstQ (fun _ _ => True) (fun _ =>
  (Reg.empty _).neg.changeP (by simp))
def nonmin := I.firstQ (fun w e => ∃ z, I.isLive w.flatten z ∧ I.isLt w.flatten z e)
  (fun c => Context.earlier I c ((signal A d).fresh d))
def labeled (b : B) := I.firstQ (fun w e => I.hasLabel w.flatten e b)
  (fun c => Context.formula ((signal A d).fresh d) (I.lab c b))

def Pair (R : ∀ w, I.El w → I.El w → Prop) (u : Input A d) :=
  ∃ e f, u.2 = .two (slot u.1 e) (slot u.1 f) ∧
    I.isLive u.1.flatten e ∧ I.isLive u.1.flatten f ∧ R u.1 e f

abbrev double (A : Type) (d : Nat) := ((signal A d).add d).add d

def secondMarks (A : Type) (d : Nat) :
    Reg (double A d).x (fun u => aligned u.1.1.1 u.1.1.2 d u.2) :=
  (Context.checkMarks (((signal A d).add d).fresh d) d (fun x => x.1.1.2)).changeP (by
    intro u
    unfold aligned
    apply forall_congr'
    intro j
    change d+j.val ∈ Words.marks _ _ _ 0 ↔ _
    rw [← Nat.zero_add (d+j.val),marks_iff,Nat.zero_add]
    rfl)

def pairReg (c b : Fin I.copies) (R : ∀ w, I.El w → I.El w → Prop)
    (a : Reg (double A d).x (fun u => R u.1.1.1 (c,u.1.2) (b,u.2))) :
    Reg (signal A d).x (fun u => ∃ p, aligned u.1 u.2 0 p ∧ I.isLive u.1.flatten (c,p) ∧
      ∃ q, aligned u.1 u.2 d q ∧ I.isLive u.1.flatten (b,q) ∧ R u.1 (c,p) (b,q)) :=
  let C := signal A d
  let F := fun (u : C.More d) q =>
    aligned u.1.1 u.1.2 d q ∧ I.isLive u.1.1.flatten (b,q) ∧ R u.1.1 (c,u.2) (b,q)
  let sub := Reg.exTuple d (x := (C.add d).x) (R := F)
    ((secondMarks A d).conj ((Context.live I b ((C.add d).fresh d)).conj a))
  Reg.exTuple d (x := C.x) (R := fun u p => aligned u.1 u.2 0 p ∧
    I.isLive u.1.flatten (c,p) ∧ ∃ q, F ⟨u,p⟩ q)
    ((matchOne A d 0).conj ((Context.live I c (C.fresh d)).conj sub))

def pairQ (R : ∀ w, I.El w → I.El w → Prop)
    (a : ∀ c b : Fin I.copies, Reg (double A d).x (fun u => R u.1.1.1 (c,u.1.2) (b,u.2))) :
    Query (I.Pair R) :=
  let Q := fun c b =>
    Query.two.conj ((Query.headQ false c.val d).conj ((Query.headQ true b.val d).conj
      (Query.ofReg (I.pairReg c b R (a c b)))))
  let P := fun (c b : Fin I.copies) (u : Input A d) =>
    (∃ s t, u.2 = .two s t) ∧
    ((pick false u.2).tag = c.val ∧ (pick false u.2).coords.length = d) ∧
    ((pick true u.2).tag = b.val ∧ (pick true u.2).coords.length = d) ∧
    ∃ p, aligned u.1 u.2 0 p ∧ I.isLive u.1.flatten (c,p) ∧
      ∃ q, aligned u.1 u.2 d q ∧ I.isLive u.1.flatten (b,q) ∧ R u.1 (c,p) (b,q)
  (Query.anyFin (R := fun c u => ∃ b, P c b u) (fun c =>
    Query.anyFin (R := P c) (Q c))).changeP (by
      rintro ⟨w,t⟩
      constructor
      · rintro ⟨c,b,⟨s,z,ht⟩,h,g,p,m,l,q,n,k,r⟩
        change t = .two s z at ht
        subst t
        have e : s = slot w (c,p) :=
          (aligned_slot w (.two s z) false c p (by simp)).mp ⟨h,m⟩
        have f : z = slot w (b,q) :=
          (aligned_slot w (.two s z) true b q (fun _ => ⟨_,_,rfl,h.2⟩)).mp ⟨g,n⟩
        exact ⟨(c,p),(b,q),by change Test.two s z = _; rw [e,f],l,k,r⟩
      · rintro ⟨⟨c,p⟩,⟨b,q⟩,ht,l,k,r⟩
        dsimp only at ht l k r
        rw [show (w,t) = (w,Test.two (slot w (c,p)) (slot w (b,q))) from congrArg (Prod.mk w) ht]
        let t := Test.two (slot w (c,p)) (slot w (b,q))
        obtain ⟨h,m⟩ := (aligned_slot w t false c p (by simp)).mpr rfl
        obtain ⟨g,n⟩ := (aligned_slot w t true b q (fun _ => ⟨_,_,rfl,h.2⟩)).mpr rfl
        exact ⟨c,b,⟨_,_,rfl⟩,h,g,p,m,l,q,n,k,r⟩)

def prior := I.pairQ (fun w e f => I.isLt w.flatten f e)
  (fun c b => Context.lt I b c (((signal A d).add d).fresh d) (((signal A d).fresh d).up d))

def adjacent := I.pairQ (fun w e f => I.isLt w.flatten f e ∧
    ¬∃ z, I.isLive w.flatten z ∧ I.isLt w.flatten f z ∧ I.isLt w.flatten z e)
  (fun c b =>
    let x := ((signal A d).add d).fresh d
    let y := ((signal A d).fresh d).up d
    (Context.lt I b c x y).conj (Context.between I b c x y).neg)

end MSOInterp
end MSO
