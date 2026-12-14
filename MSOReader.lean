-- Combine finite readers with tag-dependent starts and relate their scans to the flat signal.
import MSOTracks
namespace MSO
open Words (Test Slot marks)
variable {A B R S T : Type} {d : Nat}
abbrev Input (A : Type) (d : Nat) := List (List A) × Test d
abbrev Symbol (A : Type) := A × List Nat

def signal (A : Type) (d : Nat) : Context A (Input A d) (Symbol A) where
  w u := u.1.flatten
  x u i := (u.1.flatten.get i,marks (coord u.1 i).1 (coord u.1 i).2 u.2.coords 0)
  letter := Prod.fst
  ok _ _ := rfl

structure Calc (A R : Type) where
  size : Nat
  start : List Nat → Fin size
  step : Fin size → Symbol A → Fin size
  out : Fin size → R

namespace Calc
def base (D : Calc A R) : Machine (Symbol A) :=
  ⟨D.size,D.start [],D.step,fun _ => false⟩
def read (D : Calc A R) (u : Input A d) :=
  D.out (D.base.run ((signal A d).x u) (D.start u.2.tags))

def tags (f : List Nat → Bool) : Calc A Bool :=
  ⟨2,fun t => if f t then 1 else 0,fun q _ => q,fun q => decide (q.val = 1)⟩

@[simp] theorem tags_read (f : List Nat → Bool) (u : Input A d) :
    (tags f).read u = f u.2.tags := by
  have h {n : Nat} (w : Fin n → Symbol A) (q : Fin 2) :
      (tags f).base.run w q = q := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Machine.run]; exact ih _
  unfold read
  rw [show (tags f : Calc A Bool).start u.2.tags =
    (if f u.2.tags then (1 : Fin 2) else 0) from rfl,h]
  cases e : f u.2.tags <;> rfl

def map (g : R → S) (D : Calc A R) : Calc A S :=
  ⟨D.size,D.start,D.step,fun q => g (D.out q)⟩
@[simp] theorem map_read (g : R → S) (D : Calc A R) (u : Input A d) :
    (D.map g).read u = g (D.read u) := rfl

def zip (g : R → S → T) (D : Calc A R) (E : Calc A S) : Calc A T :=
  let dec := Machine.splitQ (D.start []) (E.start [])
  ⟨D.size * E.size,fun t => Machine.join (D.start t) (E.start t),
   fun q x => Machine.join (D.step (dec q).1 x) (E.step (dec q).2 x),
   fun q => g (D.out (dec q).1) (E.out (dec q).2)⟩

@[simp] theorem zip_read (g : R → S → T) (D : Calc A R) (E : Calc A S) (u : Input A d) :
    (D.zip g E).read u = g (D.read u) (E.read u) := by
  have h {n : Nat} (w : Fin n → Symbol A) (p : Fin D.size) (q : Fin E.size) :
      (D.zip g E).base.run w (Machine.join p q) =
      Machine.join (D.base.run w p) (E.base.run w q) := by
    induction n generalizing p q with
    | zero => rfl
    | succ n ih =>
      simp only [Machine.run,base,zip,Machine.split_join]
      exact ih _ _ _
  unfold read
  rw [show (D.zip g E).start u.2.tags = Machine.join (D.start u.2.tags) (E.start u.2.tags)
    from rfl,h]
  simp [zip,base]

def dfa (D : Calc A (Words.Answer B)) : Words.DFA A B :=
  ⟨D.size,fun t => (D.start t).val,fun _ => Fin.isLt _,
   fun q a m => (D.step (D.base.decode q) (a,m)).val,fun _ _ _ _ => Fin.isLt _,
   fun q => D.out (D.base.decode q)⟩

def row (i j : Nat) (n : Nat) := (List.range n).map (fun k => (i,j+k))

theorem row_cons (i j n : Nat) : row i j (n+1) = (i,j)::row i (j+1) n := by
  simp [row,List.range_succ_eq_map,Nat.add_assoc,Nat.add_comm 1,Function.comp_def]

def feed (D : Calc A R) (cs : List (Nat × Nat)) (q : Fin D.size) (x : A × Nat × Nat) :=
  D.step q (x.1,marks x.2.1 x.2.2 cs 0)

theorem chunk_eq (D : Calc A (Words.Answer B)) (cs : List (Nat × Nat))
    (i : Nat) (a : List A) (j : Nat) (q : Fin D.size) :
    D.dfa.chunk cs i a j q.val =
      ((a.zip (row i j a.length)).foldl (D.feed cs) q).val := by
  induction a generalizing j q with
  | nil => rfl
  | cons b a ih =>
    rw [Words.DFA.chunk,List.length_cons,row_cons,List.zip_cons_cons,List.foldl_cons]
    have e : D.dfa.step q.val b (marks i j cs 0) = (D.feed cs q (b,i,j)).val := by
      simp [dfa,feed,Machine.decode,base,q.isLt]
    rw [e,ih]

theorem scan_eq (D : Calc A (Words.Answer B)) (cs : List (Nat × Nat))
    (w : List (List A)) (i : Nat) (q : Fin D.size) :
    D.dfa.scan cs w i q.val =
      ((w.flatten.zip (grid w i)).foldl (D.feed cs) q).val := by
  induction w generalizing i q with
  | nil => rfl
  | cons a w ih =>
    rw [Words.DFA.scan,chunk_eq,ih,List.flatten_cons,grid,List.zip_append (by simp),
      List.foldl_append]
    simp [row]

theorem dfa_read (D : Calc A (Words.Answer B)) (u : Input A d) :
    D.dfa.read u.1 u.2 = D.read u := by
  have run {n : Nat} (w : Fin n → Symbol A) (q : Fin D.size) :
      D.base.run w q = (List.ofFn w).foldl D.step q := by
    induction n generalizing q with
    | zero => simp [Machine.run]; rfl
    | succ n ih => simp only [Machine.run,List.ofFn_succ,List.foldl_cons]; exact ih _ _
  have e : List.ofFn ((signal A d).x u) = (u.1.flatten.zip (grid u.1 0)).map
      (fun x => (x.1,marks x.2.1 x.2.2 u.2.coords 0)) := by
    apply List.ext_getElem
    · simp [signal]
    · intro i hi hj
      rw [List.getElem_ofFn,List.getElem_map,List.getElem_zip]
      rfl
  rw [Words.DFA.read,show D.dfa.start u.2.tags = (D.start u.2.tags).val from rfl,
    scan_eq,read,run,e,List.foldl_map]
  have dec (q : Fin D.size) : D.dfa.finish q.val = D.out q := by
    simp [dfa,Machine.decode,base,q.isLt]
  exact dec _
end Calc
end MSO
