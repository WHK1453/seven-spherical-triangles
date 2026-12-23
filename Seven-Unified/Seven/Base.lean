import Seven.Index

noncomputable section
open Classical
namespace Seven
variable {F : N → Frame} {p : V} {v : ℝ → V} {S : Finset N}

theorem apart_sets {A B : Finset N} {i j : N}
    (h : Disjoint A B) (a : i ∈ A) (b : j ∈ B) : i ≠ j := by
  rintro rfl
  exact Finset.disjoint_left.mp h a b

theorem np_ne {i j : N} (h : i ∈ nonpolar F p)
    (k : j ∈ poles F p ∨ j ∈ poles F (-p)) : i ≠ j := by
  rintro rfl
  exact Finset.mem_compl.mp h (Finset.mem_union.mpr k)

theorem ns_disj (F : N → Frame) (p : V) : Disjoint (north F p) (south F p) :=
  Finset.disjoint_left.mpr fun _ hx hy =>
    exclusive (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

theorem n_disj (F : N → Frame) (p : V) : Disjoint (north F p) (poles F p) :=
  Finset.disjoint_left.mpr fun _ h k =>
    np_ne (Finset.mem_filter.mp h).1 (.inl k) rfl

theorem s_disj (F : N → Frame) (p : V) : Disjoint (south F p) (poles F (-p)) :=
  Finset.disjoint_left.mpr fun _ h k =>
    np_ne (Finset.mem_filter.mp h).1 (.inr k) rfl

theorem list_canonical (g : Compass p v) (hp : Packing F)
    (e : ∀ i ∈ S, ∃ j : Equiv.Perm I, Polar.D ((F i).reindex j) p) :
    ∃ (r : Family S.card) (l : Indexing S S.card), ∀ i, i < S.card →
      (0 ≤ (r.tr i).l ∧ (r.tr i).l < 4) ∧ Short p v (F (l.idx i)) (r.tr i) := by
  apply list_short (S:=S) g hp (fun z => 0 ≤ z.l ∧ z.l < 4)
  intro i hi
  obtain ⟨z,u,w,h⟩ := short_locate g (e i hi)
  exact ⟨z,⟨u,w⟩,h⟩

theorem make_base (hp : Packing F) (hn : 1 ≤ (poles F (-p)).card)
    (ds : Disjoint S (poles F (-p)))
    (e : ∀ i ∈ S, ∃ j : Equiv.Perm I, Polar.D ((F i).reindex j) p) :
    ∃ (v : ℝ → V) (r : Uncut.Base (poles F (-p)).card S.card)
      (l : Indexing S S.card), Compass p v ∧ ∀ i, i < S.card →
        Short p v (F (l.idx i)) (r.family.tr i) := by
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hn
  obtain ⟨v,g',a⟩ := pole_anchor (mem_poles.mp hk)
  have g : Compass p v := by simpa using g'.neg
  obtain ⟨f,l,hl⟩ := list_canonical g hp e
  obtain ⟨r,m,hm⟩ := list_poles g' hp (Finset.erase_subset k (poles F (-p)))
    (Finset.card_erase_of_mem hk)
  refine ⟨v,⟨f,?_,r,?_,?_⟩,l,g,fun i hi => (hl i hi).2⟩
  · intro i hi
    exact (hl i hi).2.within g a (hp (apart_sets ds (l.mem i hi) hk))
      (hl i hi).1.1 (hl i hi).1.2
  · intro i hi
    have u := (Finset.mem_erase.mp (m.mem i hi)).1
    exact ⟨(hm i hi).1,a.around (hm i hi).2.2 (hp u.symm) (hm i hi).2.1⟩
  · intro i j hi hj
    have t := (Finset.mem_erase.mp (m.mem i hi)).2
    exact (hl j hj).2.hit g (hm i hi).2.2 (hp (apart_sets ds (l.mem j hj) t))

theorem north_base (hp : Packing F) (t : Typed F p) (ha : 1 ≤ (poles F p).card) :
    Nonempty (Uncut.Base (poles F p).card (north F p).card) := by
  have h : 1 ≤ (poles F (- -p)).card := by simpa using ha
  obtain ⟨_,r,_⟩ := make_base hp h (by simpa using n_disj F p) t.n
  exact ⟨by simpa using r⟩

theorem make_uncut (hp : Packing F) (t : Typed F p)
    (ha : 1 ≤ (poles F p).card) (hb : 1 ≤ (poles F (-p)).card) :
    Nonempty (Uncut.Chart (poles F p).card (poles F (-p)).card
      (north F p).card (south F p).card) := by
  obtain ⟨n⟩ := north_base hp t ha
  obtain ⟨v,r,l,g,h⟩ := make_base hp hb (s_disj F p) t.s
  obtain ⟨np,k,hk⟩ := list_poles g hp (Finset.Subset.refl (poles F p)) rfl
  obtain ⟨u,m,hm⟩ := list_canonical g.neg hp t.n
  refine ⟨⟨n,r,np,u.tr,?_,fun i hi => (hm i hi).1,?_,?_⟩⟩
  · intro i j hi hj
    have ne := np_ne (Finset.mem_filter.mp (l.mem j hj)).1 (.inl (k.mem i hi))
    exact (h j hj).space g (hk i hi).2.2 (hp ne) (hk i hi).1 (hk i hi).2.1 (r.fit j hj)
  · intro i j hi hj
    have ne := apart_sets (ns_disj F p) (m.mem i hi) (l.mem j hj)
    exact (hm i hi).2.clear g (h j hj) (hp ne) (hm i hi).1.2 (r.fit j hj)
  · intro i j hi hj
    have ne := apart_sets (n_disj F p) (m.mem j hj) (k.mem i hi)
    have pole := (hk i hi).2.2
    exact (hm j hj).2.reach g.neg (by rw [neg_neg];exact pole)
      (hp ne) (hm j hj).1.1 (hm j hj).1.2 (hk i hi).1 (hk i hi).2.1

end Seven
