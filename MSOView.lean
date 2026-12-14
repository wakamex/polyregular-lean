-- The grid is in flatten order. Its index gives the inverse of the block-coordinate map.
import MSOSemantics
import Automata
namespace MSO
open Words
variable {A B : Type} {d c : Nat}

def grid : List (List A) → Nat → List (Nat × Nat)
  | [], _ => []
  | a::w,i => ((List.range a.length).map (fun j => (i,j))) ++ grid w (i+1)

@[simp] theorem grid_length (w : List (List A)) (i : Nat) :
    (grid w i).length = w.flatten.length := by
  induction w generalizing i <;> simp_all [grid]

theorem grid_lower (w : List (List A)) (i : Nat) (x : Nat × Nat) (h : x ∈ grid w i) :
    i ≤ x.1 := by
  induction w generalizing i with
  | nil => simp [grid] at h
  | cons a w ih =>
    rw [grid,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact Nat.le_refl _
    exact Nat.le_of_succ_le (ih _ h)

theorem grid_nd (w : List (List A)) (i : Nat) : (grid w i).Nodup := by
  induction w generalizing i with
  | nil => simp [grid]
  | cons a w ih =>
    rw [grid,List.nodup_append]
    refine ⟨List.pairwise_map.mpr ?_,ih _,?_⟩
    · exact List.Pairwise.imp (fun h e => h (congrArg Prod.snd e)) List.nodup_range
    · intro x hx y hy e
      subst y
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      exact Nat.not_succ_le_self i (grid_lower _ _ _ hy)

theorem nd_index {X : Type} {l : List X} (nd : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (e : l[i] = l[j]) : i = j := by
  have h := List.pairwise_iff_getElem.mp nd
  rcases Nat.lt_trichotomy i j with a|a|a
  · exact False.elim (h i j hi hj a e)
  · exact a
  exact False.elim (h j i hj hi a e.symm)

def coord (w : List (List A)) (k : Fin w.flatten.length) :=
  (grid w 0)[k.val]'(by simpa using k.isLt)

def slot (w : List (List A)) (e : Elem c d w.flatten.length) : Slot d :=
  ⟨e.1.val,List.ofFn fun i => coord w (e.2 i),by simp⟩

theorem slot_inj (w : List (List A)) (x y : Elem c d w.flatten.length)
    (h : slot w x = slot w y) : x = y := by
  refine Prod.ext (Fin.ext (congrArg Slot.tag h)) ?_
  funext i
  have a := congrArg (fun s => s.coords[i.val]?) h
  simp [slot,i.isLt] at a
  exact Fin.ext (nd_index (grid_nd w 0) (by simpa using (x.2 i).isLt)
    (by simpa using (y.2 i).isLt) a)

def origin (c d : Nat) : Slot d := ⟨c,[],by simp⟩

namespace MSOInterp
variable [DecidableEq A] (I : MSOInterp A B d) (w : List (List A))

def slots := origin I.copies d :: (I.sorted w.flatten).map (slot w)
def rankOf (s : Slot d) : Option Nat :=
  if s ∈ I.slots w then some ((I.slots w).idxOf s) else none

variable {I} {o : List B}
theorem slots_spec (v : I.Valid o) :
    (I.slots w).length = (I.run o w.flatten).length + 1 ∧ (I.slots w).Nodup := by
  obtain ⟨p,h,_,_,lt,_⟩ := sorted_spec v w.flatten
  rw [slots,← h]
  refine ⟨by simp,List.nodup_cons.mpr ⟨?_,List.pairwise_map.mpr ?_⟩⟩
  · intro e
    obtain ⟨x,_,he⟩ := List.mem_map.mp e
    exact Nat.ne_of_lt x.1.isLt (congrArg Slot.tag he)
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj l e
    have a := slot_inj _ _ _ e
    rw [List.getElem_ofFn,List.getElem_ofFn] at a
    have b := (lt ⟨i,by simpa using hi⟩ ⟨j,by simpa using hj⟩).mp l
    rw [a] at b
    exact Nat.lt_irrefl _ ((lt _ _).mpr b)

theorem rank_iff (v : I.Valid o) (s : Slot d) (k : Nat) :
    I.rankOf w s = some k ↔ (I.slots w)[k]? = some s := by
  rw [rankOf,List.getElem?_eq_some_iff]
  split
  next h =>
    have a := List.idxOf_lt_length_iff.mpr h
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨a,List.getElem_idxOf a⟩
    · rintro ⟨b,e⟩
      exact nd_index (slots_spec w v).2 a b ((List.getElem_idxOf a).trans e.symm)
  next h =>
    simp only [reduceCtorEq,false_iff]
    rintro ⟨b,rfl⟩
    exact h (List.getElem_mem b)

def view (v : I.Valid o) (w : List (List A)) : View B d where
  word := I.run o w.flatten
  rank := I.rankOf w
  valid s k h := by
    obtain ⟨b,_⟩ := List.getElem?_eq_some_iff.mp ((rank_iff w v s k).mp h)
    rw [(slots_spec w v).1] at b
    omega
  exact_pos k h := by
    have b : k < (I.slots w).length := by rw [(slots_spec w v).1]; omega
    simp only [rank_iff w v,List.getElem?_eq_getElem b,Option.some.injEq]
    exact ⟨_,rfl,fun _ e => e.symm⟩

theorem view_tagged (v : I.Valid o) (s : Slot d) (h : (view v w).live s) :
    s.tag < I.copies + 1 := by
  change I.rankOf w s ≠ none at h
  unfold rankOf at h
  split at h
  next a =>
    rw [slots,List.mem_cons] at a
    rcases a with rfl|a
    · exact Nat.lt_succ_self _
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
    exact Nat.lt_succ_of_lt x.1.isLt
  exact False.elim (h rfl)
end MSOInterp
end MSO
