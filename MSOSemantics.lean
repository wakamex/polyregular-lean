-- Boolean evaluation, finite masks, and the sorted enumeration of live tuples.
import MSOStatement
namespace MSO
variable {A B : Type} {d n : Nat}

def pack : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n+1, f => 2 * pack n (fun i => f i.succ) + (f 0).toNat

theorem pack_lt (f : Fin n → Bool) : pack n f < 2^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    specialize ih (fun i => f i.succ)
    rw [pack, Nat.pow_succ]
    cases f 0 <;> simp <;> omega

@[simp] theorem pack_bit (f : Fin n → Bool) (i : Fin n) :
    (pack n f).testBit i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [pack]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Nat.testBit_zero]
      cases f 0 <;> simp <;> omega
    · rw [Fin.val_succ, Nat.testBit_succ, show
        (2 * pack n (fun k => f k.succ) + (f 0).toNat) / 2 =
        pack n (fun k => f k.succ) by cases f 0 <;> simp <;> omega]
      exact ih _ j

variable [DecidableEq A]
theorem Form.evalB_iff {fo so : Nat} (w : List A) (ρ : Fin fo → Fin w.length)
    (σ : Fin so → Fin w.length → Bool) (φ : Form A fo so) :
    φ.evalB w ρ σ = true ↔ φ.eval w ρ (fun j i => σ j i = true) := by
  induction φ with
  | imp p q hp hq =>
    simp [evalB, eval, ← hp, ← hq]
    cases p.evalB w ρ σ <;> simp
  | exFO p ih => simp [evalB, eval, ih]
  | exSO p ih =>
    classical
    simp only [evalB, List.any_eq_true, List.mem_range, ih, eval]
    constructor
    · rintro ⟨m, _, h⟩
      refine ⟨fun i => m.testBit i.val = true, ?_⟩
      refine Eq.mp (congrArg (fun s => p.eval w ρ s) ?_) h
      funext j; rcases j with ⟨_|k, _⟩ <;> rfl
    · rintro ⟨S, h⟩
      refine ⟨pack _ (fun i => decide (S i)), pack_lt _, ?_⟩
      refine Eq.mp (congrArg (fun s => p.eval w ρ s) ?_) h
      funext j i; rcases j with ⟨_|k, _⟩ <;> simp [consEnv]
  | _ => simp [evalB, eval]

theorem tuples_mem (t : Fin d → Fin n) : t ∈ allTuples d n := by
  induction d with
  | zero =>
    simp only [allTuples, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_map]
    refine ⟨t 0, by simp, fun i => t i.succ, ih _, ?_⟩
    funext j; rcases j with ⟨_|k, _⟩ <;> rfl

theorem unique_product {X Y Z : Type} {xs : List X} {ys : List Y}
    (hx : xs.Nodup) (hy : ys.Nodup) (f : X → Y → Z)
    (inj : ∀ x y a b, f x y = f a b → x = a ∧ y = b) :
    (xs.flatMap fun x => ys.map (f x)).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h e => h (inj _ _ _ _ e).2) hy
  · refine List.Pairwise.imp ?_ hx
    intro x a h u hu v hv
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    exact fun e => h (inj _ _ _ _ e).1

theorem tuples_nd (d n : Nat) : (allTuples d n).Nodup := by
  induction d with
  | zero => simp [allTuples]
  | succ d ih =>
    rw [allTuples]
    apply unique_product (List.nodup_finRange _) ih
    intro x y a b h
    exact ⟨congrFun h 0, funext fun i => congrFun h i.succ⟩

section
variable {X : Type} (r : X → X → Bool)
@[simp] theorem in_insert (x y : X) (l : List X) :
    x ∈ insertBy r y l ↔ x = y ∨ x ∈ l := by
  induction l with
  | nil => simp [insertBy]
  | cons a l ih =>
    rw [insertBy]
    split <;> simp [ih, or_left_comm]

@[simp] theorem in_sort (x : X) (l : List X) : x ∈ sortBy r l ↔ x ∈ l := by
  induction l <;> simp_all [sortBy]

theorem ordered (l : List X) (nd : l.Nodup)
    (tot : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → r x y = true ∨ r y x = true)
    (tr : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, r x y = true → r y z = true → r x z = true) :
    (sortBy r l).Pairwise (fun x y => r x y = true) := by
  have ins : ∀ x ∈ l, ∀ s : List X, (∀ y ∈ s, y ∈ l ∧ x ≠ y) →
      s.Pairwise (fun a b => r a b = true) →
      (insertBy r x s).Pairwise (fun a b => r a b = true) := by
    intro x hx s
    induction s with
    | nil => simp [insertBy]
    | cons a s ih =>
      intro sub pw
      obtain ⟨ha, ne⟩ := sub a (by simp)
      have tail := fun y (h : y ∈ s) => sub y (by simp [h])
      obtain ⟨head, rest⟩ := List.pairwise_cons.mp pw
      rw [insertBy]
      split
      next h =>
        refine List.pairwise_cons.mpr ⟨?_, pw⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact h
        exact tr x hx a ha y (tail y hy).1 h (head y hy)
      next h =>
        refine List.pairwise_cons.mpr ⟨?_, ih tail rest⟩
        intro y hy
        rcases (in_insert ..).mp hy with rfl|hy
        · exact (tot _ hx a ha ne).resolve_left h
        exact head y hy
  suffices ∀ s : List X, s.Nodup → (∀ y ∈ s, y ∈ l) →
      (sortBy r s).Pairwise (fun a b => r a b = true) from this l nd (by simp)
  intro s
  induction s with
  | nil => simp [sortBy]
  | cons a s ih =>
    intro hn sub
    obtain ⟨na, ns⟩ := List.nodup_cons.mp hn
    have tail := fun y (h : y ∈ s) => sub y (by simp [h])
    rw [sortBy]
    refine ins a (sub a (by simp)) _ ?_ (ih ns tail)
    intro y hy
    rw [in_sort] at hy
    exact ⟨tail y hy, fun e => na (e ▸ hy)⟩
end

theorem mapped_positions {X Y : Type} (f : X → Option Y) (s : List X)
    (h : ∀ x ∈ s, f x ≠ none) :
    ∃ p : Fin (s.filterMap f).length → X,
      List.ofFn p = s ∧
      (∀ x, x ∈ s ↔ ∃ i, p i = x) ∧
      (∀ i, f (p i) = some ((s.filterMap f).get i)) ∧
      (∀ R : X → X → Prop, s.Pairwise R → ∀ i j, i.val < j.val → R (p i) (p j)) := by
  induction s with
  | nil =>
    simp only [List.filterMap_nil, List.length_nil]
    exact ⟨Fin.elim0, by simp, by simp, fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
  | cons x s ih =>
    obtain ⟨p, ep, hp, hf, hr⟩ := ih (fun y hy => h y (by simp [hy]))
    cases e : f x with
    | none => exact False.elim (h x (by simp) e)
    | some b =>
      rw [List.filterMap_cons, e]
      change ∃ p : Fin ((s.filterMap f).length + 1) → X, _
      refine ⟨consEnv x p, ?_, ?_, ?_, ?_⟩
      · change List.ofFn (@consEnv _ (s.filterMap f).length x p) = _
        rw [List.ofFn_succ]
        exact congrArg (List.cons x) ep
      · intro y
        rw [List.mem_cons, hp]
        constructor
        · rintro (rfl|⟨i,rfl⟩)
          · exact ⟨0,rfl⟩
          exact ⟨i.succ,rfl⟩
        · rintro ⟨⟨_|k,hk⟩,rfl⟩
          · exact .inl rfl
          exact .inr ⟨⟨k,Nat.lt_of_succ_lt_succ hk⟩,rfl⟩
      · rintro ⟨_|k,hk⟩
        · exact e
        exact hf ⟨k,Nat.lt_of_succ_lt_succ hk⟩
      · intro R pw
        obtain ⟨head, tail⟩ := List.pairwise_cons.mp pw
        rintro ⟨_|k,hk⟩ ⟨_|j,hj⟩ lt
        · exact False.elim (Nat.not_lt_zero _ lt)
        · exact head _ ((hp _).mpr ⟨⟨j,Nat.lt_of_succ_lt_succ hj⟩,rfl⟩)
        · exact False.elim (Nat.not_lt_zero _ lt)
        exact hr R tail ⟨k,Nat.lt_of_succ_lt_succ hk⟩ ⟨j,Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ lt)

namespace MSOInterp
variable {I : MSOInterp A B d} {outAlpha : List B}

def sorted (I : MSOInterp A B d) (w : List A) :=
  sortBy (I.isLtB w) ((allElems I.copies d w.length).filter (I.isLiveB w))

theorem sorted_spec (v : I.Valid outAlpha) (w : List A) :
    ∃ p : Fin (I.run outAlpha w).length → Elem I.copies d w.length,
      List.ofFn p = I.sorted w ∧
      (∀ i, I.isLive w (p i)) ∧
      (∀ e, I.isLive w e → ∃ i, p i = e) ∧
      (∀ i j, i.val < j.val ↔ I.isLt w (p i) (p j)) ∧
      (∀ i b, (I.run outAlpha w).get i = b ↔ I.hasLabel w (p i) b) := by
  let l := (allElems I.copies d w.length).filter (I.isLiveB w)
  let s := sortBy (I.isLtB w) l
  let f := fun e => outAlpha.find? (I.hasLabelB w e)
  have live : ∀ e, e ∈ l ↔ I.isLive w e := by
    intro e
    have he : e ∈ allElems I.copies d w.length :=
      List.mem_flatMap.mpr ⟨e.1, by simp, List.mem_map.mpr ⟨e.2, tuples_mem _, rfl⟩⟩
    simp [l, he, isLiveB, Form.evalB_iff, isLive, show
      (fun j i => @emptySOB w.length j i = true) = emptySO by funext j; exact Fin.elim0 j]
  have mem : ∀ e, e ∈ s ↔ I.isLive w e := by simp [s, live]
  have lab : ∀ e b, I.hasLabelB w e b = true ↔ I.hasLabel w e b := by
    simp [hasLabelB, Form.evalB_iff, hasLabel, show
      (fun j i => @emptySOB w.length j i = true) = emptySO by funext j; exact Fin.elim0 j]
  have lt : ∀ e a, I.isLtB w e a = true ↔ I.isLt w e a := by
    simp [isLtB, Form.evalB_iff, isLt, show
      (fun j i => @emptySOB w.length j i = true) = emptySO by funext j; exact Fin.elim0 j]
  have pw : s.Pairwise (I.isLt w) := by
    apply List.Pairwise.imp (fun h => (lt _ _).mp h)
    apply ordered
    · apply List.Pairwise.filter
      exact unique_product (List.nodup_finRange _) (tuples_nd _ _) Prod.mk
        (by simp)
    · simp only [live, lt]
      intro x hx y hy
      exact v.ord_total w x y hx hy
    · simp only [live, lt]
      intro x hx y hy z hz
      exact v.ord_trans w x y z hx hy hz
  have full : ∀ e ∈ s, f e ≠ none := by
    intro e he h
    obtain ⟨b,hb,hb',_⟩ := v.label_unique w e ((mem e).mp he)
    exact List.find?_eq_none.mp h b hb ((lab e b).mpr hb')
  obtain ⟨p,ep,hp,hf,hr⟩ := mapped_positions f s full
  have hl := fun i => (mem _).mp ((hp _).mpr ⟨i,rfl⟩)
  refine ⟨p,ep,hl,fun e h => (hp e).mp ((mem e).mpr h),?_,?_⟩
  · intro i j
    refine ⟨hr _ pw i j, fun h => ?_⟩
    by_cases eq : i = j
    · subst j
      exact False.elim (v.ord_irrefl w _ (hl i) h)
    by_cases rev : j.val < i.val
    · exact False.elim (v.ord_irrefl w _ (hl i)
        (v.ord_trans w _ _ _ (hl i) (hl j) (hl i) h (hr _ pw j i rev)))
    omega
  · intro i b
    have hb := (lab _ _).mp (List.find?_some (hf i))
    obtain ⟨a,_,_,uniq⟩ := v.label_unique w _ (hl i)
    exact ⟨fun e => e ▸ hb, fun h => (uniq _ hb).trans (uniq _ h).symm⟩

theorem represents_run (v : I.Valid outAlpha) : I.Represents (I.run outAlpha) := by
  intro w
  obtain ⟨p,_,h⟩ := sorted_spec v w
  exact ⟨p,h⟩

private theorem lower {X : Type} {m n : Nat} {R : X → X → Prop}
    {p : Fin m → X} {q : Fin n → X}
    (cover : ∀ i, ∃ j, q j = p i)
    (po : ∀ i j, i.val < j.val ↔ R (p i) (p j))
    (qo : ∀ i j, i.val < j.val ↔ R (q i) (q j)) :
    ∀ i j, q j = p i → i.val ≤ j.val := by
  rintro ⟨k,hk⟩
  induction k with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ k ih =>
    intro j h
    obtain ⟨a,ha⟩ := cover ⟨k,by omega⟩
    have le := ih (by omega) a ha
    have lt : a.val < j.val := (qo a j).mpr (by
      rw [ha,h]
      exact (po _ _).mp (Nat.lt_succ_self k))
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt le lt)

omit [DecidableEq A] in
theorem represents_unique {f g : List A → List B} (_v : I.Valid outAlpha)
    (hf : I.Represents f) (hg : I.Represents g) (w : List A) : f w = g w := by
  obtain ⟨p,l,s,o,b⟩ := hf w
  obtain ⟨q,L,S,O,B'⟩ := hg w
  have pq := fun i => S _ (l i)
  have qp := fun j => s _ (L j)
  have eq : ∀ i j, q j = p i → i.val = j.val :=
    fun i j h => Nat.le_antisymm (lower pq o O i j h) (lower qp O o j i h.symm)
  apply List.ext_getElem
  · apply Classical.byContradiction; intro h
    by_cases lt : (f w).length < (g w).length
    · obtain ⟨i,hi⟩ := qp ⟨_,lt⟩
      have := eq _ _ hi.symm
      change i.val = (f w).length at this
      omega
    obtain ⟨j,hj⟩ := pq ⟨(g w).length,by omega⟩
    have := eq _ _ hj
    change (g w).length = j.val at this
    omega
  · intro k hk hk'
    obtain ⟨j,hj⟩ := pq ⟨k,hk⟩
    have e : j = ⟨k,hk'⟩ := Fin.ext (eq _ _ hj).symm
    subst j
    apply (b ⟨k,hk⟩ _).mpr
    rw [← hj]
    exact (B' ⟨k,hk'⟩ _).mp rfl

theorem eq_run {f : List A → List B} (v : I.Valid outAlpha) (hf : I.Represents f) :
    ∀ w, f w = I.run outAlpha w := represents_unique v hf (represents_run v)
end MSOInterp
end MSO
#print axioms MSO.Form.evalB_iff
#print axioms MSO.MSOInterp.represents_run
#print axioms MSO.MSOInterp.represents_unique
#print axioms MSO.MSOInterp.eq_run
