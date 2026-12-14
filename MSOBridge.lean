-- Transfer the finite witness bound and executable decision procedures to standard MSO.
import General
import MSOStatement
import MSOWitness
import MSOSemantics
import MSOBuchi
import MSOInterpretation

namespace MSO
variable {A B : Type} {d e : Nat} [DecidableEq A]
  (inAlpha : List A) (hIn : ∀ a, a ∈ inAlpha) (outAlpha : List B)
  (I : MSOInterp A B d) (J : MSOInterp A B e)
  (hI : I.Valid outAlpha) (hJ : J.Valid outAlpha)

def msoHorizon (inAlpha : List A) (outAlpha : List B)
    (I : MSOInterp A B d) (J : MSOInterp A B e) : Nat :=
  Words.horizon (I.result outAlpha).size (J.result outAlpha).size inAlpha.length d e
    (max (I.copies+1) (J.copies+1))

omit [DecidableEq A] in
private theorem widen {T : Words.Interpretation A B d} {m n : Nat}
    (h : T.Tagged m) (le : m ≤ n) : T.Tagged n :=
  fun w s hs => Nat.lt_of_lt_of_le (h w s hs) le

include hIn hI hJ in
theorem mso_short_witness :
    (∀ w, I.run outAlpha w = J.run outAlpha w) ↔
    ∀ w : List A, w.length ≤ msoHorizon inAlpha outAlpha I J →
      I.run outAlpha w = J.run outAlpha w :=
  Words.short_witness inAlpha hIn (msoToInterpretation outAlpha I hI)
    (msoToInterpretation outAlpha J hJ) (max (I.copies+1) (J.copies+1))
    (widen (msoToInterpretation_tagged _ _ hI) (Nat.le_max_left _ _))
    (widen (msoToInterpretation_tagged _ _ hJ) (Nat.le_max_right _ _))

variable [DecidableEq B]

def mso_equiv_decidable (inAlpha : List A) (hIn : ∀ a, a ∈ inAlpha)
    (outAlpha : List B) (I : MSOInterp A B d) (J : MSOInterp A B e)
    (hI : I.Valid outAlpha) (hJ : J.Valid outAlpha) :
    Decidable (∀ w, I.run outAlpha w = J.run outAlpha w) :=
  Words.polyregular_all inAlpha hIn (msoToInterpretation outAlpha I hI)
    (msoToInterpretation outAlpha J hJ) (max (I.copies+1) (J.copies+1))
    (widen (msoToInterpretation_tagged _ _ hI) (Nat.le_max_left _ _))
    (widen (msoToInterpretation_tagged _ _ hJ) (Nat.le_max_right _ _))

def mso_represents_equiv_decidable (inAlpha : List A) (hIn : ∀ a, a ∈ inAlpha)
    (outAlpha : List B) (I : MSOInterp A B d) (J : MSOInterp A B e)
    (hI : I.Valid outAlpha) (hJ : J.Valid outAlpha) {f g : List A → List B}
    (hf : I.Represents f) (hg : J.Represents g) : Decidable (∀ w, f w = g w) :=
  match mso_equiv_decidable inAlpha hIn outAlpha I J hI hJ with
  | .isTrue eq => .isTrue fun w => (MSOInterp.eq_run hI hf w).trans
      ((eq w).trans (MSOInterp.eq_run hJ hg w).symm)
  | .isFalse ne => .isFalse fun eq => ne fun w => (MSOInterp.eq_run hI hf w).symm.trans
      ((eq w).trans (MSOInterp.eq_run hJ hg w))

private theorem bool_all (a : Bool) : a ∈ [false,true] := by cases a <;> simp

def msoSquaring_run_equiv :
    Decidable (∀ w, msoSquaring.run [false,true] w = msoSquaring.run [false,true] w) :=
  mso_equiv_decidable [false,true] bool_all [false,true] msoSquaring msoSquaring
    msoSquaring_valid msoSquaring_valid

def msoSquaring_self_equiv : Decidable (∀ w, squaringFn w = squaringFn w) :=
  mso_represents_equiv_decidable [false,true] bool_all [false,true] msoSquaring msoSquaring
    msoSquaring_valid msoSquaring_valid msoSquaring_represents msoSquaring_represents

#print axioms msoToInterpretation
#print axioms msoHorizon
#print axioms msoSquaring_run_equiv
#print axioms mso_short_witness
#print axioms mso_equiv_decidable
#print axioms mso_represents_equiv_decidable
#print axioms msoSquaring_self_equiv
end MSO
