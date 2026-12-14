-- Combine the queries into the two observations of a marked-position interpretation.
import MSORanks
import Template
namespace MSO
open Words (Slot Test View)
variable {A B : Type} {d : Nat} [DecidableEq A]
namespace MSOInterp
variable (I : MSOInterp A B d)

def labels : List B → Calc A (Option B)
  | [] => (Calc.tags (fun _ => false)).map (fun _ => none)
  | b::bs => (I.labeled b).device.zip (fun x y => if x then some b else y) (labels bs)

variable {I} {o : List B} (v : I.Valid o) (w : List (List A)) (s t : Slot d)
include v in
theorem label_mem (b : B) (h : (view v w).label s = some b) : b ∈ o := by
  obtain ⟨e,_,he,hb⟩ := (I.labeled b).spec _ |>.mp ((label_spec v w s b).mpr h)
  obtain ⟨a,ha,_,uniq⟩ := v.label_unique _ e he
  exact (uniq b hb).symm ▸ ha

theorem labels_spec : (I.labels o).read (w,.one s) = (view v w).label s := by
  suffices ∀ l : List B, (∀ b, (view v w).label s = some b → b ∈ l) →
      (I.labels l).read (w,.one s) = (view v w).label s from this o (label_mem v w s)
  intro l
  induction l with
  | nil =>
    intro h
    rw [labels,Calc.map_read]
    cases e : (view v w).label s with
    | none => rfl
    | some b => exact False.elim (List.not_mem_nil (h b e))
  | cons b l ih =>
    intro h
    rw [labels,Calc.zip_read]
    split
    next e => exact ((label_spec v w s b).mp e).symm
    next e =>
      apply ih
      intro a ha
      exact (List.mem_cons.mp (h a ha)).resolve_left (fun eq =>
        e ((label_spec v w s b).mpr (eq ▸ ha)))

variable (I)
def liveTest := (Query.orig (A := A) (d := d) false I.copies).device.zip
  (· || ·) I.active.device

def prevTest := ((Query.orig (A := A) (d := d) true I.copies).device.zip
  (fun a b => a && !b) I.nonmin.device).zip (· || ·) I.adjacent.device

def lessTest := ((Query.orig (A := A) (d := d) true I.copies).device.zip
  (· && ·) I.active.device).zip (· || ·) I.prior.device

variable {I}
theorem live_spec :
    I.liveTest.read (w,.one s) = true ↔ (view v w).live s := by
  rw [liveTest,Calc.zip_read,Bool.or_eq_true,Query.spec,active_spec v]
  change s = origin I.copies d ∨ 0 < (view v w).pos s ↔ _
  rw [← zero_rank v w s,View.live,View.pos]
  cases (view v w).rank s <;> simp <;> omega

theorem prev_spec :
    I.prevTest.read (w,.two s t) = true ↔ (view v w).prev s t := by
  rw [prevTest,Calc.zip_read,Calc.zip_read,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,Query.spec,nonmin_spec v,adjacent_spec v]
  change (t = origin I.copies d ∧ ¬1 < (view v w).pos s) ∨ _ ↔ _
  rw [← zero_rank v w t,View.prev,View.pos,View.pos]
  cases (view v w).rank t <;> simp <;> omega

theorem less_spec :
    I.lessTest.read (w,.two s t) = true ↔ (view v w).less s t := by
  rw [lessTest,Calc.zip_read,Calc.zip_read,Bool.or_eq_true,Bool.and_eq_true,
    Query.spec,active_spec v,prior_spec v]
  change (t = origin I.copies d ∧ 0 < (view v w).pos s) ∨ _ ↔ _
  rw [← zero_rank v w t,View.less,View.live,View.pos,View.pos]
  cases (view v w).rank t <;> simp <;> omega

variable (I)
def oneResult (o : List B) : Calc A (Words.Answer B) :=
  I.liveTest.zip (fun b l => (b = true,l,False)) (I.labels o)
def twoResult : Calc A (Words.Answer B) :=
  I.prevTest.zip (fun b l => (b = true,none,l = true)) I.lessTest
def result (o : List B) : Calc A (Words.Answer B) :=
  (Calc.tags (fun l => decide (l.length = 2))).zip
    (fun b r => if b then r.1 else r.2) ((I.oneResult o).zip Prod.mk I.twoResult)

variable {I}
theorem marked_spec (u : Test d) :
    (I.result o).dfa.read w u = u.observe (view v w) := by
  refine (Calc.dfa_read _ (w,u)).trans ?_
  rw [result,Calc.zip_read,Calc.tags_read,Calc.zip_read]
  cases u with
  | one s =>
    change (I.oneResult o).read (w,.one s) = _
    rw [oneResult,Calc.zip_read,propext (live_spec v w s),labels_spec v]
    rfl
  | two s t =>
    change I.twoResult.read (w,.two s t) = _
    rw [twoResult,Calc.zip_read,propext (prev_spec v w s t),propext (less_spec v w s t)]
    rfl
end MSOInterp

def msoToInterpretation (o : List B) (I : MSOInterp A B d) (v : I.Valid o) :
    Words.Interpretation A B d :=
  ⟨I.run o,MSOInterp.view v,fun _ => rfl,(I.result o).dfa,MSOInterp.marked_spec v⟩

theorem msoToInterpretation_run (o : List B) (I : MSOInterp A B d) (v : I.Valid o) :
    (msoToInterpretation o I v).run = I.run o := rfl

theorem msoToInterpretation_tagged (o : List B) (I : MSOInterp A B d) (v : I.Valid o) :
    (msoToInterpretation o I v).Tagged (I.copies+1) :=
  fun w => MSOInterp.view_tagged w v
end MSO
