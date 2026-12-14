# Do two polyregular programs agree on every string?

Suppose one program prints its input once for each letter in it. On `abc` it
prints `abcabcabc`. Another prints the input backwards once for each letter,
then reverses the entire result: `cbacbacba` becomes `abcabcabc`. These two
agree even on strings we've never tried. **Can an algorithm always tell**,
given any two programs in this class, whether there's *some* input on which
they disagree?

This is the [equivalence problem for polyregular string functions](https://arxiv.org/abs/2604.11935).
Our proposed answer is **yes**. The proof gives a number you can compute
from the two descriptions. If they ever disagree, they disagree on a string
no longer than that number. The bound is much too big for practical testing.

**Status:** AI-generated proof, checked by Lean 4.34.0. No human has
validated it. The most useful thing to check is whether the formal statement
captures the intended problem. We came across the question while working on
program synthesis and are sharing the proof in case it's useful.

## What Lean checks

Start in [General.lean](General.lean). The main result is
[`Words.short_witness`](General.lean#L17). In ordinary notation:

> For any two valid marked-tuple interpretations T and U over a finite
> input alphabet, T(w) = U(w) for all words w if and only if T(w) = U(w)
> for every word of length at most H.

[`horizon`](General.lean#L14) computes H from the two state counts, alphabet
size, two tuple dimensions and a common bound on the number of tags.
The dimensions can differ. There is no quadratic restriction and no
hypothesis about how fast the outputs grow. Equality means the same letters
**in the same order**, not just the same length or letter counts.

[`Words.polyregular_all`](General.lean#L35) turns this into a decision
procedure when output letters have decidable equality. It enumerates all
words up to H, including the empty word. The older result in
[Equivalence.lean](Equivalence.lean) assumes a quadratic bound; it is not
the main theorem.

## Where the literature enters

[Bojańczyk, Kiefer and Lhote, Theorem 7 (2019)](https://arxiv.org/pdf/1905.13190#page=6)
characterize polyregular string functions by monadic second-order (MSO)
interpretations. Each output position is named by a tag and a tuple of
input positions. In the example above, the pair (i, j) names letter j in
copy i. Logical formulas say which tuples occur, which letters they carry
and which tuple comes first.

The Lean proof starts **after** translating these tests to finite automata.
It does not formalize Theorem 7 or that translation. Here is how to check
the connection:

* [Presentation.lean](Presentation.lean) defines `Slot` and `View`. A slot
  holds a tag and at most d coordinates. The input is split into blocks,
  so a coordinate is a block number and an offset. Each rank in the output
  has exactly one live slot. Rank zero is an extra origin with no letter.
* [Automata.lean](Automata.lean) defines `Interpretation`. Its reader sees
  the input with the coordinates of one or two slots marked. It must answer
  membership, label, predecessor and order queries for **every** splitting
  into blocks. The result must spell the actual output of `run`.
  [`Tagged`](Template.lean#L41) bounds the live tags.
* To represent an MSO interpretation, use one mark per coordinate, keeping
  all marks that coincide. A predecessor test says that one position comes
  before another and no selected position lies between. These are MSO tests
  on words, hence regular. Use a separate tag for the origin. For ill-formed
  slots use the inactive-slot conventions in `View`. The finitely many
  tests can share one reader by selecting its initial state from the tags
  and arities. Block boundaries need not be read.

Thus the part worth auditing is the passage from the usual model to these
hypotheses. The result concerns finite strings, not equivalence at
higher-order types or arbitrary polynomial-time programs.

## A worked instance: squaring

[Squaring.lean](Squaring.lean) checks that the hypotheses are not vacuous.
Squaring, `w ↦ w^|w|`, is the standard polyregular function that is not
regular. Over `Bool` it is an `Interpretation` of dimension 2 with two tags,
and [`Squaring.squaring_short_witness`](Squaring.lean) applies the main
theorem to it. Output position `x·n+y+1` is the slot (copy `x`, letter `y`).
The reader keeps 21 bits about the marks it has seen and is proved correct
for every splitting into blocks. This covers one function, not the general
translation above.

### Formalized MSO bridge

[`MSO_BRIDGE.md`](MSO_BRIDGE.md) summarizes the 15 added `MSO*.lean` modules
(2,069 lines, zero changes to upstream files), which formalize finite-word MSO
interpretations ([`MSOStatement.lean`](MSOStatement.lean), 179 lines), prove
the finite-word Buchi theorem, and compile any valid MSO interpretation into
`Words.Interpretation` ([`MSOBridge.lean`](MSOBridge.lean)) to give a
computable `Decidable (∀ w, f w = g w)` directly on standard MSO
interpretations, verified on squaring in [`MSOWitness.lean`](MSOWitness.lean).

## How the proof works

1. **Bound the shape of a counterexample.** [Cover.lean](Cover.lean)
   reduces any disagreement to one on a short template, such as
   `a(bc)⁺d(e)⁺`. Each repeated piece acts the same on both readers'
   unmarked states whether read once or twice. The template is short,
   but the repetition counts are still unbounded.
2. **Bound the repetitions.** [Unfold.lean](Unfold.lean) describes a
   position inside a repeated piece by its copy number and offset.
   [Drop.lean](Drop.lean) reduces the number of freely varying coordinates.
   [Descent.lean](Descent.lean) concludes that some bounded choice of
   repetition counts still distinguishes the two outputs.

[General.lean](General.lean) combines the two bounds. This proves
decidability; no practical running-time or space bound is claimed.

## Check it

With Lean 4.34.0, a POSIX shell and Make, from a fresh checkout:

```sh
sh check.sh
```

The build uses Lean core only, writes objects under `.build/`, and prints
the axioms of the main results: `propext`, `Classical.choice` and
`Quot.sound`. There are no `sorry` placeholders or added axioms.
