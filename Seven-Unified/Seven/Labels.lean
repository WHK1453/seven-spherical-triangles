import Seven.Base
noncomputable section
open Classical
namespace Seven

theorem Indexing.join {A B : Finset N} {a b : ℕ} (l : Indexing A a) (r : Indexing B b)
    (ds : Disjoint A B) : ∃ z : Indexing (A ∪ B) (a+b),
    (∀ i, i < a → z.idx i = l.idx i) ∧ ∀ i, i < b → z.idx (a+i) = r.idx i := by
  let f := fun i => if i < a then l.idx i else r.idx (i-a)
  have m (i) (hi : i < a+b) : f i ∈ A ∪ B := by
    unfold f
    split
    · exact Finset.mem_union_left _ (l.mem i (by omega))
    · exact Finset.mem_union_right _ (r.mem _ (by omega))
  have n (i j) (hi : i < a+b) (hj : j < a+b) (ij : i ≠ j) : f i ≠ f j := by
    unfold f
    split_ifs
    · exact l.inj i j (by omega) (by omega) ij
    · exact apart_sets ds (l.mem _ (by omega)) (r.mem _ (by omega))
    · exact apart_sets ds.symm (r.mem _ (by omega)) (l.mem _ (by omega))
    · exact r.inj _ _ (by omega) (by omega) (by omega)
  refine ⟨⟨f,m,n⟩,fun i hi => if_pos hi,fun i _ => ?_⟩
  change f (a+i) = _
  simp [f]

structure Labels (a b u d t : ℕ) (x y z w : ℕ → N) (k : N) (e : ℕ → N) where
  fn : ℕ → N
  inj : ∀ i j, i < 7 → j < 7 → i ≠ j → fn i ≠ fn j
  p1 : ∀ i, i < a → fn i = x i
  p2 : ∀ i, i < b → fn (a+i) = y i
  p3 : ∀ i, i < u → fn (a+b+i) = z i
  p4 : ∀ i, i < d → fn (a+b+u+i) = w i
  p5 : fn (a+b+u+d) = k
  p6 : ∀ i, i < t → fn (a+b+u+d+1+i) = e i

set_option maxHeartbeats 1500000 in
theorem label_all {F : N → Frame} {p : V} {k : N} {t : ℕ}
    (hk : k ∈ crossers F p) (ht : (crossers F p).card = t+1)
    (x : Indexing (poles F p) (poles F p).card)
    (y : Indexing (poles F (-p)) (poles F (-p)).card)
    (z : Indexing (north F p) (north F p).card)
    (w : Indexing (south F p) (south F p).card)
    (e : Indexing ((crossers F p).erase k) t) :
    Nonempty (Labels (poles F p).card (poles F (-p)).card (north F p).card
      (south F p).card t x.idx y.idx z.idx w.idx k e.idx) := by
  let A := poles F p ∪ poles F (-p)
  have au : Disjoint A (north F p) := Finset.disjoint_left.mpr fun _ h n =>
    Finset.mem_compl.mp (Finset.mem_filter.mp n).1 h
  have ad : Disjoint (A ∪ north F p) (south F p) := by
    apply Finset.disjoint_left.mpr
    intro i hi s
    rcases Finset.mem_union.mp hi with h|h
    · exact Finset.mem_compl.mp (Finset.mem_filter.mp s).1 h
    · exact Finset.disjoint_left.mp (ns_disj F p) h s
  have ac : Disjoint (A ∪ north F p ∪ south F p) (crossers F p) := by
    apply Finset.disjoint_left.mpr
    intro i hi c
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp c
    simp only [Finset.mem_union] at hi
    rcases hi with (h|h)|h
    · exact Finset.mem_compl.mp a h
    · exact b (Finset.mem_union_left _ h)
    · exact b (Finset.mem_union_right _ h)
  let one : Indexing {k} 1 := ⟨fun _ => k,fun _ _ => by simp,fun i j hi hj ij => by omega⟩
  obtain ⟨l,a,b⟩ := x.join y (pole_disjoint F p)
  obtain ⟨m,c,d⟩ := l.join z au
  obtain ⟨n,f,g⟩ := m.join w ad
  obtain ⟨r,h,j⟩ := n.join one (Finset.disjoint_left.mpr (by
    intro i hi he
    rw [Finset.mem_singleton.mp he] at hi
    exact Finset.disjoint_left.mp ac hi hk))
  obtain ⟨s,o,q⟩ := r.join e (Finset.disjoint_left.mpr (by
    intro i hi he
    obtain ⟨ne,ce⟩ := Finset.mem_erase.mp he
    rcases Finset.mem_union.mp hi with u|u
    · exact Finset.disjoint_left.mp ac u ce
    · exact ne (Finset.mem_singleton.mp u)))
  have tot := total F p
  refine ⟨⟨s.idx,fun i j hi hj => s.inj i j (by omega) (by omega),?_,?_,?_,?_,?_,q⟩⟩
  · intro i hi
    rw [o _ (by omega),h _ (by omega),f _ (by omega),c _ (by omega),a _ hi]
  · intro i hi
    rw [o _ (by omega),h _ (by omega),f _ (by omega),c _ (by omega),b _ hi]
  · intro i hi
    rw [o _ (by omega),h _ (by omega),f _ (by omega),d _ hi]
  · intro i hi
    rw [o _ (by omega),h _ (by omega),g _ hi]
  · rw [o _ (by omega)]
    exact j 0 (by decide)
end Seven
