-- Standard finite-word MSO syntax, semantics, and string-to-string MSO
-- interpretations (Bojanczyk, Kiefer, and Lhote 2019, Definitions 1 and 2,
-- with finite copy tags per Footnote 1; copies = 1 is the copy-free case).
--
-- LOCKED STATEMENT FILE: do not edit during proof development.

namespace MSO

/-- Monadic second-order (MSO) formulas over finite words of alphabet `A`,
    with `fo` free first-order (position) variables and `so` free monadic
    second-order (position-set) variables, indexed by De Bruijn indices. -/
inductive Form (A : Type) : Nat → Nat → Type where
  | label (a : A) (x : Fin fo) : Form A fo so
  | lt (x y : Fin fo) : Form A fo so
  | eq (x y : Fin fo) : Form A fo so
  | mem (x : Fin fo) (X : Fin so) : Form A fo so
  | bot : Form A fo so
  | imp (φ ψ : Form A fo so) : Form A fo so
  | exFO (φ : Form A (fo + 1) so) : Form A fo so
  | exSO (φ : Form A fo (so + 1)) : Form A fo so

/-- Extend a De Bruijn environment with a new value at index 0. -/
def consEnv {α : Type} {n : Nat} (v : α) (ρ : Fin n → α) : Fin (n + 1) → α
  | ⟨0, _⟩ => v
  | ⟨k + 1, hk⟩ => ρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Concatenate two `d`-tuples of positions into a `(d + d)`-tuple. -/
def pairEnv {α : Type} {d : Nat} (p q : Fin d → α) : Fin (d + d) → α :=
  fun i =>
    if h : i.val < d then
      p ⟨i.val, h⟩
    else
      q ⟨i.val - d, by omega⟩

/-- Textbook Prop-valued semantics of MSO over a finite word `w : List A`. -/
def Form.eval {A : Type} (w : List A) :
    {fo so : Nat} → (Fin fo → Fin w.length) → (Fin so → Fin w.length → Prop) →
    Form A fo so → Prop
  | _, _, ρ, _, .label a x => w[(ρ x).val]'(ρ x).isLt = a
  | _, _, ρ, _, .lt x y => (ρ x).val < (ρ y).val
  | _, _, ρ, _, .eq x y => ρ x = ρ y
  | _, _, ρ, σ, .mem x X => σ X (ρ x)
  | _, _, _, _, .bot => False
  | _, _, ρ, σ, .imp φ ψ => φ.eval w ρ σ → ψ.eval w ρ σ
  | _, _, ρ, σ, .exFO φ => ∃ p : Fin w.length, φ.eval w (consEnv p ρ) σ
  | _, _, ρ, σ, .exSO φ => ∃ S : Fin w.length → Prop, φ.eval w ρ (consEnv S σ)

/-- Computable Bool-valued semantics of MSO over a finite word `w : List A`. -/
def Form.evalB {A : Type} [DecidableEq A] (w : List A) :
    {fo so : Nat} → (Fin fo → Fin w.length) → (Fin so → Fin w.length → Bool) →
    Form A fo so → Bool
  | _, _, ρ, _, .label a x => decide (w[(ρ x).val]'(ρ x).isLt = a)
  | _, _, ρ, _, .lt x y => decide ((ρ x).val < (ρ y).val)
  | _, _, ρ, _, .eq x y => decide (ρ x = ρ y)
  | _, _, ρ, σ, .mem x X => σ X (ρ x)
  | _, _, _, _, .bot => false
  | _, _, ρ, σ, .imp φ ψ => !φ.evalB w ρ σ || ψ.evalB w ρ σ
  | _, _, ρ, σ, .exFO φ =>
      (List.finRange w.length).any (fun p => φ.evalB w (consEnv p ρ) σ)
  | _, _, ρ, σ, .exSO φ =>
      (List.range (2 ^ w.length)).any
        (fun mask => φ.evalB w ρ (consEnv (fun i => mask.testBit i.val) σ))

/-- Standard abbreviations for derived MSO connectives. -/
def Form.not {A : Type} {fo so : Nat} (φ : Form A fo so) : Form A fo so :=
  .imp φ .bot

def Form.top {A : Type} {fo so : Nat} : Form A fo so :=
  .imp .bot .bot

def Form.or {A : Type} {fo so : Nat} (φ ψ : Form A fo so) : Form A fo so :=
  .imp φ.not ψ

def Form.and {A : Type} {fo so : Nat} (φ ψ : Form A fo so) : Form A fo so :=
  (Form.imp φ ψ.not).not

def Form.le {A : Type} {fo so : Nat} (x y : Fin fo) : Form A fo so :=
  Form.or (.lt x y) (.eq x y)

/-- A `d`-dimensional string-to-string MSO interpretation from `List A` to
    `List B` with `copies` copy tags (`copies = 1` is pure `d`-tuples). -/
structure MSOInterp (A B : Type) (d : Nat) where
  copies : Nat
  dom : Fin copies → Form A d 0
  lab : Fin copies → B → Form A d 0
  ord : Fin copies → Fin copies → Form A (d + d) 0

/-- An element of the output universe candidate set on an input of length `n`. -/
abbrev Elem (copies d n : Nat) := Fin copies × (Fin d → Fin n)

def emptySO {n : Nat} : Fin 0 → Fin n → Prop := fun i => Fin.elim0 i
def emptySOB {n : Nat} : Fin 0 → Fin n → Bool := fun i => Fin.elim0 i

def MSOInterp.isLive {A B : Type} {d : Nat}
    (I : MSOInterp A B d) (w : List A) (e : Elem I.copies d w.length) : Prop :=
  (I.dom e.1).eval w e.2 emptySO

def MSOInterp.hasLabel {A B : Type} {d : Nat}
    (I : MSOInterp A B d) (w : List A) (e : Elem I.copies d w.length) (b : B) : Prop :=
  (I.lab e.1 b).eval w e.2 emptySO

def MSOInterp.isLt {A B : Type} {d : Nat}
    (I : MSOInterp A B d) (w : List A)
    (e1 e2 : Elem I.copies d w.length) : Prop :=
  (I.ord e1.1 e2.1).eval w (pairEnv e1.2 e2.2) emptySO

/-- Validity of an MSO string-to-string interpretation over output alphabet
    `outAlpha`: every live output element receives a unique letter from
    `outAlpha`, and `ord` defines a strict linear order on live elements. -/
structure MSOInterp.Valid {A B : Type} {d : Nat}
    (I : MSOInterp A B d) (outAlpha : List B) : Prop where
  label_unique : ∀ (w : List A) (e : Elem I.copies d w.length),
    I.isLive w e →
    ∃ b, b ∈ outAlpha ∧ I.hasLabel w e b ∧ ∀ b', I.hasLabel w e b' → b' = b
  ord_irrefl : ∀ (w : List A) (e : Elem I.copies d w.length),
    I.isLive w e → ¬ I.isLt w e e
  ord_trans : ∀ (w : List A) (e1 e2 e3 : Elem I.copies d w.length),
    I.isLive w e1 → I.isLive w e2 → I.isLive w e3 →
    I.isLt w e1 e2 → I.isLt w e2 e3 → I.isLt w e1 e3
  ord_total : ∀ (w : List A) (e1 e2 : Elem I.copies d w.length),
    I.isLive w e1 → I.isLive w e2 → e1 ≠ e2 →
    I.isLt w e1 e2 ∨ I.isLt w e2 e1

/-- Semantics of an MSO string-to-string interpretation (Bojanczyk, Kiefer,
    and Lhote 2019, Definitions 1 and 2): `I` represents `f : List A → List B`
    iff for every input word `w`, the ordered model of `f w` is isomorphic to
    the interpreted structure `(Live(I, w), isLt, hasLabel)`. -/
def MSOInterp.Represents {A B : Type} {d : Nat}
    (I : MSOInterp A B d) (f : List A → List B) : Prop :=
  ∀ w : List A,
    ∃ posOf : Fin (f w).length → Elem I.copies d w.length,
      (∀ i, I.isLive w (posOf i)) ∧
      (∀ e, I.isLive w e → ∃ i, posOf i = e) ∧
      (∀ i j, i.val < j.val ↔ I.isLt w (posOf i) (posOf j)) ∧
      (∀ i b, (f w)[i.val]'i.isLt = b ↔ I.hasLabel w (posOf i) b)

/-- Computable enumeration of all `d`-tuples of positions in `Fin n`. -/
def allTuples (d n : Nat) : List (Fin d → Fin n) :=
  match d with
  | 0 => [fun i => Fin.elim0 i]
  | d' + 1 =>
      (List.finRange n).flatMap fun x =>
        (allTuples d' n).map fun f => consEnv x f

/-- Computable enumeration of all candidate elements `(tag, tuple)`. -/
def allElems (copies d n : Nat) : List (Elem copies d n) :=
  (List.finRange copies).flatMap fun c =>
    (allTuples d n).map fun t => (c, t)

/-- Computable insertion sort on a list using a strict Boolean comparator. -/
def insertBy {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insertBy lt x ys

def sortBy {α : Type} (lt : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy lt x (sortBy lt xs)

def MSOInterp.isLiveB {A B : Type} [DecidableEq A] {d : Nat}
    (I : MSOInterp A B d) (w : List A) (e : Elem I.copies d w.length) : Bool :=
  (I.dom e.1).evalB w e.2 emptySOB

def MSOInterp.hasLabelB {A B : Type} [DecidableEq A] {d : Nat}
    (I : MSOInterp A B d) (w : List A) (e : Elem I.copies d w.length) (b : B) : Bool :=
  (I.lab e.1 b).evalB w e.2 emptySOB

def MSOInterp.isLtB {A B : Type} [DecidableEq A] {d : Nat}
    (I : MSOInterp A B d) (w : List A)
    (e1 e2 : Elem I.copies d w.length) : Bool :=
  (I.ord e1.1 e2.1).evalB w (pairEnv e1.2 e2.2) emptySOB

/-- Executable string-to-string transduction computed by `I` over `outAlpha`. -/
def MSOInterp.run {A B : Type} [DecidableEq A] {d : Nat}
    (outAlpha : List B) (I : MSOInterp A B d) (w : List A) : List B :=
  let live := (allElems I.copies d w.length).filter (I.isLiveB w)
  let sorted := sortBy (I.isLtB w) live
  sorted.filterMap fun e => outAlpha.find? fun b => I.hasLabelB w e b

end MSO
