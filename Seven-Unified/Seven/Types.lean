import Seven.Axis

noncomputable section
open Classical RealInnerProductSpace
namespace Seven

theorem permute (b : Frame) (e : Equiv.Perm I) :
    Strict (b.reindex e) = Strict b ∧ Closed (b.reindex e) = Closed b ∧
    ∀ x, Vertex (b.reindex e) x ↔ Vertex b x := by
  refine ⟨?_,?_,?_⟩
  · ext x
    simp only [Strict,Set.mem_setOf_eq,OrthonormalBasis.reindex_apply]
    exact ⟨fun h i => by simpa using h (e i),fun h i => h (e.symm i)⟩
  · ext x
    simp only [Closed,Set.mem_setOf_eq,OrthonormalBasis.reindex_apply]
    exact ⟨fun h i => by simpa using h (e i),fun h i => h (e.symm i)⟩
  · intro x
    simp only [Vertex,OrthonormalBasis.reindex_apply]
    exact ⟨fun ⟨i,h⟩ => ⟨_,h⟩,fun ⟨i,h⟩ => ⟨e i,by simpa using h⟩⟩

theorem first_two (b : Frame) {i j : I} (h : i ≠ j) :
    ∃ e : Equiv.Perm I, b.reindex e 0 = b i ∧ b.reindex e 1 = b j := by
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset I).card < (Finset.univ : Finset I).card by
      rw [Finset.card_pair h]; simp [I])
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  let f : I → I := ![i,j,k]
  have hf : Function.Injective f := by
    intro r s he
    fin_cases r <;> fin_cases s <;> simp [f] at he ⊢ <;> grind
  let g := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩)
  exact ⟨g.symm,by rw [OrthonormalBasis.reindex_apply];rfl,
    by rw [OrthonormalBasis.reindex_apply];rfl⟩

theorem asD {b : Frame} {p : V} (hp : -p ∉ Strict b) (h : Up b (-p)) :
    ∃ e : Equiv.Perm I, Polar.D (b.reindex e) p := by
  obtain ⟨i,j,ij,hi,hj⟩ := h
  obtain ⟨e,h0,h1⟩ := first_two b ij
  rw [inner_neg_right,neg_pos] at hi hj
  refine ⟨e,h0 ▸ hi,h1 ▸ hj,?_⟩
  by_contra! hl
  apply hp
  rw [← (permute b e).1]
  intro k
  rw [inner_neg_right,neg_pos]
  fin_cases k
  · simpa only [Fin.zero_eta,h0] using hi
  · change ⟪b.reindex e 1,p⟫ < 0
    rw [h1]; exact hj
  · exact hl

theorem not_closed {b : Frame} {p : V} (hu : ‖p‖ = 1)
    (h : ¬Vertex b p) (hh : ¬Up b p) : p ∉ Closed b := by
  intro hc
  obtain ⟨i,hi⟩ := pos_coord hc (norm_ne_zero_iff.mp (by simp [hu]))
  apply h
  refine ⟨i,unit_of_support hc hu i (fun j hj => le_antisymm ?_ (hc j))⟩
  exact le_of_not_gt fun ht => hh ⟨j,i,hj,ht,hi⟩

theorem asC {b : Frame} {p : V} (hu : ‖p‖ = 1)
    (ha : ¬Vertex b p) (hb : ¬Vertex b (-p)) (hn : ¬Up b p) (hs : ¬Up b (-p)) :
    ∃ e : Equiv.Perm I, Polar.C (b.reindex e) p := by
  have h1 := not_closed hu ha hn
  have h2 := not_closed (show ‖-p‖ = 1 by simp [hu]) hb hs
  simp only [Closed,Set.mem_setOf_eq,not_forall,not_le,inner_neg_right,neg_lt_zero] at h1 h2
  obtain ⟨i,hi⟩ := h1
  obtain ⟨j,hj⟩ := h2
  obtain ⟨e,h0,h1⟩ := first_two b (show i ≠ j by rintro rfl; linarith)
  refine ⟨e,by rw [h0];exact hi,by rw [h1];exact hj,?_⟩
  have ni : e.symm 2 ≠ i := by
    rw [OrthonormalBasis.reindex_apply] at h0
    rw [← b.orthonormal.linearIndependent.injective h0]
    exact e.symm.injective.ne (by decide)
  have nj : e.symm 2 ≠ j := by
    rw [OrthonormalBasis.reindex_apply] at h1
    rw [← b.orthonormal.linearIndependent.injective h1]
    exact e.symm.injective.ne (by decide)
  rw [OrthonormalBasis.reindex_apply]
  refine le_antisymm (le_of_not_gt fun ht => hn ⟨_,_,nj,ht,hj⟩) (le_of_not_gt fun ht => ?_)
  exact hs ⟨_,_,ni,by simpa only [inner_neg_right,neg_pos] using ht,
    by simpa only [inner_neg_right,neg_pos] using hi⟩

structure Typed (F : N → Frame) (p : V) : Prop where
  n : ∀ i ∈ north F p, ∃ e : Equiv.Perm I, Polar.D ((F i).reindex e) (-p)
  s : ∀ i ∈ south F p, ∃ e : Equiv.Perm I, Polar.D ((F i).reindex e) p
  c : ∀ i ∈ crossers F p, ∃ e : Equiv.Perm I, Polar.C ((F i).reindex e) p

theorem classify {F : N → Frame} {p : V} (hp : Packing F) (hu : ‖p‖ = 1)
    (a : 1 ≤ (poles F p).card) (b : 1 ≤ (poles F (-p)).card) : Typed F p := by
  constructor
  · intro i hi
    apply asD <;> rw [neg_neg]
    · exact pole_boundary hp a i
    · exact (Finset.mem_filter.mp hi).2
  · intro i hi
    exact asD (pole_boundary hp b i) (Finset.mem_filter.mp hi).2
  · intro i hi
    obtain ⟨hn,hh⟩ := Finset.mem_sdiff.mp hi
    have hm := hn
    simp only [nonpolar,Finset.mem_compl,Finset.mem_union,mem_poles,not_or] at hm
    exact asC hu hm.1 hm.2 (fun t => hh (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hn,t⟩))) (fun t => hh (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hn,t⟩)))

end Seven
