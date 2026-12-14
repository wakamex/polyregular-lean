-- Each track is checked separately so repeated coordinates and missing marks are distinguished.
import MSOReader
namespace MSO
open Words (Slot Test marks)
variable {A B : Type} {d : Nat}

theorem marks_iff (i j : Nat) (cs : List (Nat × Nat)) (h k : Nat) :
    h+k ∈ marks i j cs h ↔ cs[k]? = some (i,j) := by
  induction cs generalizing h k with
  | nil => simp [marks]
  | cons c cs ih =>
    obtain ⟨b,l⟩ := c
    have low (cs : List (Nat × Nat)) (m t : Nat) (lt : t < m) :
        t ∉ marks i j cs m := by
      induction cs generalizing m with
      | nil => simp [marks]
      | cons a cs ih =>
        obtain ⟨a,b⟩ := a
        rw [marks]
        split <;> simp [ih (m+1) (by omega),Nat.ne_of_lt lt]
    cases k with
    | zero =>
      rw [marks]
      split <;> simp_all only [Nat.add_zero,List.getElem?_cons_zero,Option.some.injEq,
        Prod.mk.injEq,List.mem_cons,low cs (h+1) h (by omega)] <;> grind
    | succ k =>
      rw [marks,show h+k.succ = h+1+k by omega]
      split <;> simp [ih,show h+1+k ≠ h by omega]

def pick (r : Bool) : Test d → Slot d
  | .one s => s
  | .two s t => if r then t else s

def header (r : Bool) (c n : Nat) (l : List Nat) : Bool :=
  let k := if r && decide (l.length = 4) then 2 else 0
  decide (l[k]? = some c ∧ l[k+1]? = some n)

@[simp] theorem header_spec (r : Bool) (c n : Nat) (t : Test d) :
    header r c n t.tags = true ↔ (pick r t).tag = c ∧ (pick r t).coords.length = n := by
  cases t <;> cases r <;> simp [header,pick,Test.tags]

def aligned (w : List (List A)) (t : Test d) (k : Nat)
    (p : Fin d → Fin w.flatten.length) :=
  ∀ j : Fin d, t.coords[k+j.val]? = some (coord w (p j))

theorem aligned_slot {c : Nat} (w : List (List A)) (t : Test d) (r : Bool)
    (a : Fin c) (p : Fin d → Fin w.flatten.length)
    (h : r = true → ∃ s b, t = .two s b ∧ s.coords.length = d) :
    ((pick r t).tag = a.val ∧ (pick r t).coords.length = d) ∧
      aligned w t (if r then d else 0) p ↔ pick r t = slot w (a,p) := by
  have aux (j : Fin d) (len : (pick r t).coords.length = d) :
      t.coords[(if r then d else 0)+j.val]? = (pick r t).coords[j.val]? := by
    cases r with
    | false =>
      cases t with
      | one => simp [pick,Test.coords]
      | two s b =>
        change s.coords.length = d at len
        simp [pick,Test.coords,List.getElem?_append_left (show j.val < s.coords.length by omega)]
    | true =>
      obtain ⟨s,b,rfl,hs⟩ := h rfl
      simp [Test.coords,pick,List.getElem?_append_right (show s.coords.length ≤ d+j.val by omega),hs]
  constructor
  · rintro ⟨⟨tag,len⟩,e⟩
    have eq : (pick r t).coords = List.ofFn (fun j => coord w (p j)) := by
      apply List.ext_getElem
      · simp [len]
      · intro i hi _
        have z := e ⟨i,by omega⟩
        rw [aux _ len,List.getElem?_eq_getElem hi] at z
        rw [List.getElem_ofFn]
        exact Option.some.inj z
    generalize pick r t = s at *
    cases s
    simp_all [slot]
  · intro e
    have len : (pick r t).coords.length = d := by simp [e,slot]
    exact ⟨⟨by rw [e]; rfl,len⟩,fun j => by rw [aux j len,e]; simp [slot,j.isLt]⟩

namespace Context
variable {U X : Type} {C : Context A U X}
def checkMarks (v : C.Var d) (k : Nat) (m : X → List Nat) :
    Reg C.x (fun u => ∀ j : Fin d, k+j.val ∈ m (C.x u (v.val u j))) :=
  (Reg.every (R := fun j u => k+j.val ∈ m (C.x u (v.val u j))) (List.finRange d)
    (fun j => ⟨Machine.hit (fun x => v.bits x j && decide (k+j.val ∈ m x)),by
      intro u
      rw [Machine.hit_spec]
      simp [v.spec]⟩)).changeP (by simp)
end Context

abbrev Base (A : Type) (d : Nat) := signal A d
def matchOne (A : Type) (d k : Nat) :
    Reg ((signal A d).add d).x (fun u => aligned u.1.1 u.1.2 k u.2) :=
  (Context.checkMarks ((signal A d).fresh d) k (fun x => x.1.2)).changeP (by
    intro u
    unfold aligned
    apply forall_congr'
    intro j
    change k+j.val ∈ marks _ _ _ 0 ↔ _
    rw [← Nat.zero_add (k+j.val),marks_iff,Nat.zero_add]
    rfl)
end MSO
