-- Compile on typed tracks first, then expose the two natural-number masks.
import MSOAtoms
namespace MSO
open Machine
abbrev Track (A : Type) (f s : Nat) := A × (Fin f → Bool) × (Fin s → Bool)
variable {A : Type} {f s : Nat}

def pushF (x : Track A f s) (b : Bool) : Track A (f+1) s :=
  (x.1, consEnv b x.2.1, x.2.2)
def pushS (x : Track A f s) (b : Bool) : Track A f (s+1) :=
  (x.1, x.2.1, consEnv b x.2.2)
def marked (w : List A) (ρ : Fin f → Fin w.length)
    (σ : Fin s → Fin w.length → Bool) (i : Fin w.length) : Track A f s :=
  (w.get i, fun x => decide (ρ x = i), fun j => σ j i)

variable [DecidableEq A]

def Form.machine : {f s : Nat} → Form A f s → Machine (Track A f s)
  | _,_,.label a x => hit fun t => t.2.1 x && decide (t.1 = a)
  | _,_,.lt x y => before (fun t => t.2.1 x) (fun t => t.2.1 y)
  | _,_,.eq x y => hit fun t => t.2.1 x && t.2.1 y
  | _,_,.mem x j => hit fun t => t.2.1 x && t.2.2 j
  | _,_,.bot => hit fun _ => false
  | _,_,.imp p q => comb (fun a b => !a || b) p.machine q.machine
  | _,_,.exFO p => project (comb (· && ·) (single fun t => t.2.1 0) p.machine) pushF
  | _,_,.exSO p => project p.machine pushS

theorem Form.machine_spec (w : List A) (ρ : Fin f → Fin w.length)
    (σ : Fin s → Fin w.length → Bool) (p : Form A f s) :
    p.machine.accepts (marked w ρ σ) ↔ p.eval w ρ (fun j i => σ j i = true) := by
  induction p with
  | imp p q hp hq =>
    rw [machine,comb_spec,eval,← hp,← hq]
    unfold accepts
    cases p.machine.final (p.machine.run (marked w ρ σ) p.machine.start) <;> simp
  | exFO p ih =>
    rw [machine,project_spec,eval]
    have aux (b : Fin w.length → Bool) :
        (comb (· && ·) (single fun t => t.2.1 0) p.machine).accepts
          (fun i => pushF (marked w ρ σ i) (b i)) ↔
        (∃ x, ∀ i, b i = decide (x = i)) ∧
          p.machine.accepts (fun i => pushF (marked w ρ σ i) (b i)) := by
      rw [comb_spec,Bool.and_eq_true]
      exact and_congr (single_spec _ _) Iff.rfl
    have eq (x : Fin w.length) :
        (fun i => pushF (marked w ρ σ i) (decide (x = i))) = marked w (consEnv x ρ) σ := by
      funext i
      refine Prod.ext rfl ?_
      refine Prod.ext ?_ rfl
      funext j
      rcases j with ⟨_|k,_⟩ <;> rfl
    simp only [aux]
    constructor
    · rintro ⟨b,⟨x,h⟩,hb⟩
      rw [funext h,eq,ih] at hb
      exact ⟨x,hb⟩
    · rintro ⟨x,h⟩
      exact ⟨_,⟨x,fun _ => rfl⟩,by rw [eq,ih]; exact h⟩
  | exSO p ih =>
    classical
    rw [machine,project_spec,eval]
    have eq (b : Fin w.length → Bool) :
        (fun i => pushS (marked w ρ σ i) (b i)) = marked w ρ (consEnv b σ) := by
      funext i
      refine Prod.ext rfl ?_
      refine Prod.ext rfl ?_
      funext j
      rcases j with ⟨_|k,_⟩ <;> rfl
    simp only [eq, ih]
    constructor
    · rintro ⟨b,h⟩
      refine ⟨fun i => b i = true, Eq.mp (congrArg (fun s => p.eval w ρ s) ?_) h⟩
      funext j; rcases j with ⟨_|k,_⟩ <;> rfl
    · rintro ⟨S,h⟩
      refine ⟨fun i => decide (S i), Eq.mp (congrArg (fun s => p.eval w ρ s) ?_) h⟩
      funext j i; rcases j with ⟨_|k,_⟩ <;> simp [consEnv]
  | lt x y => rw [machine,before_spec]; simp [marked,eval]
  | _ => rw [machine,hit_spec]; simp [marked,eval] <;> first | exact decide_eq_true_iff | exact eq_comm

structure MSODFA (A : Type) where
  count : Nat
  start : Nat
  ready : start < count
  step : Nat → A → Nat → Nat → Nat
  legal : ∀ q a x y, q < count → step q a x y < count
  final : Nat → Bool

def Machine.decode {X : Type} (D : Machine X) (q : Nat) : Fin D.size :=
  if h : q < D.size then ⟨q,h⟩ else D.start

def toDFA (D : Machine (Track A f s)) : MSODFA A :=
  ⟨D.size,D.start.val,D.start.isLt,
    fun q a x y => (D.move (D.decode q)
      (a,fun i => x.testBit i.val,fun j => y.testBit j.val)).val,
    fun _ _ _ _ _ => Fin.isLt _,fun q => D.final (D.decode q)⟩

def Form.compile (p : Form A f s) := toDFA p.machine

def MSODFA.scan (D : MSODFA A) : {n : Nat} → (Fin n → A × Nat × Nat) → Nat → Nat
  | 0,_,q => q
  | n+1,w,q => D.scan (fun i : Fin n => w i.succ)
      (D.step q (w 0).1 (w 0).2.1 (w 0).2.2)

def masks (t : Track A f s) := (t.1,pack f t.2.1,pack s t.2.2)

omit [DecidableEq A] in
theorem scan_spec {n : Nat} (D : Machine (Track A f s)) (w : Fin n → Track A f s)
    (q : Fin D.size) : (toDFA D).scan (fun i => masks (w i)) q.val = (D.run w q).val := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [MSODFA.scan,run]
    simpa [toDFA,masks,decode,q.isLt] using ih (fun i => w i.succ) (D.move q (w 0))

def MSODFA.recognizes {n : Nat} (D : MSODFA A) (w : Fin n → A × Nat × Nat) :=
  D.final (D.scan w D.start) = true

theorem Form.compile_eval (w : List A) (ρ : Fin f → Fin w.length)
    (σ : Fin s → Fin w.length → Bool) (p : Form A f s) :
    p.compile.recognizes (fun i => masks (marked w ρ σ i)) ↔
      p.eval w ρ (fun j i => σ j i = true) := by
  rw [← machine_spec, MSODFA.recognizes,compile,
    show (toDFA p.machine).start = p.machine.start.val from rfl,scan_spec]
  simp [toDFA,decode,accepts]

theorem Form.compile_evalB (w : List A) (ρ : Fin f → Fin w.length)
    (σ : Fin s → Fin w.length → Bool) (p : Form A f s) :
    p.compile.recognizes (fun i => masks (marked w ρ σ i)) ↔ p.evalB w ρ σ = true := by
  rw [compile_eval,evalB_iff]
end MSO
#print axioms MSO.Form.compile_evalB
#print axioms MSO.Form.compile_eval
