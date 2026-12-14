-- Translate quantified order queries into arithmetic on the ranks of the sorted enumeration.
import MSOQueries
namespace MSO.MSOInterp
open Words (View Slot Test)
variable {A B : Type} {d : Nat} [DecidableEq A] {I : MSOInterp A B d} {o : List B}
  (v : I.Valid o) (w : List (List A)) (s t : Slot d)

theorem zero_rank : (view v w).rank s = some 0 ↔ s = origin I.copies d := by
  change I.rankOf w s = _ ↔ _
  rw [rank_iff w v]
  simp [slots,eq_comm]

theorem succ_rank (p : Fin (I.run o w.flatten).length → I.El w)
    (hp : List.ofFn p = I.sorted w.flatten) (i : Fin (I.run o w.flatten).length) :
    (view v w).rank s = some (i.val+1) ↔ s = slot w (p i) := by
  change I.rankOf w s = _ ↔ _
  rw [rank_iff w v,slots,← hp]
  simp [i.isLt,eq_comm]

theorem pos_succ (k : Nat) :
    (view v w).pos s = k+1 ↔ (view v w).rank s = some (k+1) := by
  unfold View.pos
  cases (view v w).rank s <;> simp

theorem valid_idx (k : Nat) (h : (view v w).pos s = k+1) :
    k < (I.run o w.flatten).length :=
  (view v w).valid _ _ ((pos_succ v w s k).mp h)

theorem active_spec (u : Test d) :
    I.active.device.read (w,u) = true ↔ 0 < (view v w).pos (pick false u) := by
  rw [I.active.spec]
  obtain ⟨p,hp,l,sur,_,_⟩ := sorted_spec v w.flatten
  constructor
  · rintro ⟨e,h,he,_⟩
    obtain ⟨i,rfl⟩ := sur e he
    rw [(pos_succ v w _ _).mpr ((succ_rank v w _ p hp i).mpr h)]
    omega
  · intro h
    cases e : (view v w).pos (pick false u) with
    | zero => omega
    | succ k =>
      let i : Fin (I.run o w.flatten).length := ⟨k,valid_idx v w _ k e⟩
      exact ⟨p i,(succ_rank v w _ p hp i).mp ((pos_succ v w _ k).mp e),l i,trivial⟩

theorem label_spec (b : B) :
    (I.labeled b).device.read (w,.one s) = true ↔ (view v w).label s = some b := by
  rw [(I.labeled b).spec]
  obtain ⟨p,hp,l,sur,_,lab⟩ := sorted_spec v w.flatten
  unfold View.label
  constructor
  · rintro ⟨e,h,he,hb⟩
    obtain ⟨i,rfl⟩ := sur e he
    rw [(pos_succ v w s _).mpr ((succ_rank v w s p hp i).mpr h),Words.look]
    exact List.getElem?_eq_some_iff.mpr ⟨i.isLt,(lab i b).mpr hb⟩
  · cases e : (view v w).pos s with
    | zero => simp [Words.look]
    | succ k =>
      intro h
      let i : Fin (I.run o w.flatten).length := ⟨k,valid_idx v w _ k e⟩
      obtain ⟨_,hb⟩ := List.getElem?_eq_some_iff.mp (show (I.run o w.flatten)[k]? = some b from h)
      exact ⟨p i,(succ_rank v w s p hp i).mp ((pos_succ v w s k).mp e),l i,(lab i b).mp hb⟩

theorem nonmin_spec :
    I.nonmin.device.read (w,.two s t) = true ↔ 1 < (view v w).pos s := by
  rw [I.nonmin.spec]
  obtain ⟨p,hp,l,sur,lt,_⟩ := sorted_spec v w.flatten
  constructor
  · rintro ⟨e,h,he,z,hz,r⟩
    obtain ⟨i,rfl⟩ := sur e he
    obtain ⟨j,rfl⟩ := sur z hz
    have := (lt j i).mpr r
    rw [(pos_succ v w s _).mpr ((succ_rank v w s p hp i).mpr h)]
    omega
  · intro h
    cases e : (view v w).pos s with
    | zero => omega
    | succ k =>
      let i : Fin (I.run o w.flatten).length := ⟨k,valid_idx v w _ k e⟩
      let j : Fin (I.run o w.flatten).length := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
      exact ⟨p i,(succ_rank v w s p hp i).mp ((pos_succ v w s k).mp e),l i,
        p j,l j,(lt j i).mp (show 0 < k by omega)⟩

theorem pair_spec (R : ∀ w, I.El w → I.El w → Prop)
    (H : Nat → Nat → Prop) (pos : ∀ i j, H i j → 0 < i ∧ 0 < j)
    (h : ∀ p : Fin (I.run o w.flatten).length → I.El w,
      (∀ i, I.isLive w.flatten (p i)) →
      (∀ e, I.isLive w.flatten e → ∃ i, p i = e) →
      (∀ i j, i.val < j.val ↔ I.isLt w.flatten (p i) (p j)) →
      ∀ i j, R w (p i) (p j) ↔ H (i.val+1) (j.val+1)) :
    I.Pair R (w,.two s t) ↔ H ((view v w).pos s) ((view v w).pos t) := by
  obtain ⟨p,hp,l,sur,lt,_⟩ := sorted_spec v w.flatten
  specialize h p l sur lt
  constructor
  · rintro ⟨e,f,eq,he,hf,r⟩
    obtain ⟨i,rfl⟩ := sur e he
    obtain ⟨j,rfl⟩ := sur f hf
    obtain ⟨a,b⟩ := Test.two.inj eq
    rw [(pos_succ v w s _).mpr ((succ_rank v w s p hp i).mpr a),
      (pos_succ v w t _).mpr ((succ_rank v w t p hp j).mpr b)]
    exact (h i j).mp r
  · intro r
    obtain ⟨a,b⟩ := pos _ _ r
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt a)
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt b)
    rw [hi,hj] at r
    let x : Fin (I.run o w.flatten).length := ⟨i,valid_idx v w s i hi⟩
    let y : Fin (I.run o w.flatten).length := ⟨j,valid_idx v w t j hj⟩
    refine ⟨p x,p y,?_,l x,l y,(h x y).mpr r⟩
    exact Test.two.injEq _ _ _ _ |>.mpr
      ⟨(succ_rank v w s p hp x).mp ((pos_succ v w s i).mp hi),
       (succ_rank v w t p hp y).mp ((pos_succ v w t j).mp hj)⟩

theorem prior_spec :
    I.prior.device.read (w,.two s t) = true ↔
      0 < (view v w).pos t ∧ (view v w).pos t < (view v w).pos s := by
  rw [I.prior.spec]
  apply pair_spec v w s t _ (fun i j => 0 < j ∧ j < i) (by intros; omega)
  intro p _ _ lt i j
  simp [← lt]

theorem adjacent_spec :
    I.adjacent.device.read (w,.two s t) = true ↔
      0 < (view v w).pos t ∧ (view v w).pos t + 1 = (view v w).pos s := by
  rw [I.adjacent.spec]
  apply pair_spec v w s t _ (fun i j => 0 < j ∧ j+1 = i) (by intros; omega)
  intro p l sur lt i j
  constructor
  · rintro ⟨a,b⟩
    have h := (lt j i).mpr a
    by_cases e : j.val+1 = i.val
    · omega
    let k : Fin (I.run o w.flatten).length := ⟨j.val+1,by omega⟩
    exact False.elim (b ⟨p k,l k,(lt j k).mp (Nat.lt_succ_self _),
      (lt k i).mp (show j.val+1 < i.val by omega)⟩)
  · rintro ⟨_,h⟩
    refine ⟨(lt j i).mp (by omega),?_⟩
    rintro ⟨z,hz,a,b⟩
    obtain ⟨k,rfl⟩ := sur z hz
    have := (lt j k).mpr a
    have := (lt k i).mpr b
    omega
end MSO.MSOInterp
