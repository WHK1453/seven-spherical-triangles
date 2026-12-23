import Seven.Spacing
noncomputable section
open Classical RealInnerProductSpace
namespace Seven

structure Indexing (S : Finset N) (n : ℕ) where
  idx : ℕ → N
  mem : ∀ i, i < n → idx i ∈ S
  inj : ∀ i j, i < n → j < n → i ≠ j → idx i ≠ idx j

theorem indexing (S : Finset N) : Nonempty (Indexing S S.card) := by
  let f := S.orderEmbOfFin rfl
  let g := fun i : ℕ => if h : i < S.card then f ⟨i,h⟩ else 0
  refine ⟨⟨g,fun i hi => ?_,fun i j hi hj ne => ?_⟩⟩
  · rw [show g i = f ⟨i,hi⟩ from dif_pos hi]
    exact S.orderEmbOfFin_mem _ _
  · simp only [g,dif_pos hi,dif_pos hj]
    exact f.injective.ne (fun e => ne (congrArg Fin.val e))

theorem ordered {S : Finset N} (P : N → ℝ → Prop) (ex : ∀ i ∈ S, ∃ t, P i t)
    (apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x y, P i x → P j y → Crossing.Split x y) :
    ∃ (r : PoleRow S.card) (l : Indexing S S.card), ∀ i, i < S.card → P (l.idx i) (r.start i) := by
  choose! f hf using ex
  have inj : Set.InjOn f ↑S := by
    intro i hi j hj e
    by_contra ne
    have h := apart i hi j hj ne _ _ (hf i hi) (hf j hj)
    unfold Crossing.Split at h
    grind
  let A := S.image f
  have eq : A.card = S.card := Finset.card_image_of_injOn inj
  let g := A.orderEmbOfFin eq
  let x := fun i : ℕ => if h : i < S.card then g ⟨i,h⟩ else 0
  have hit (i) (h : i < S.card) : ∃ j ∈ S, f j = x i := by
    unfold x
    rw [dif_pos h]
    exact Finset.mem_image.mp (A.orderEmbOfFin_mem eq _)
  choose! l hl he using hit
  have ne (i j) (hi : i < S.card) (hj : j < S.card) (ij : i ≠ j) : l i ≠ l j := by
    intro e
    have u := (he i hi).symm.trans ((congrArg f e).trans (he j hj))
    simp only [x,dif_pos hi,dif_pos hj] at u
    exact ij (congrArg Fin.val (g.injective u))
  have m (i) (hi : i < S.card) : P (l i) (x i) := by rw [← he i hi]; exact hf _ (hl i hi)
  refine ⟨⟨x,?_⟩,⟨l,hl,ne⟩,m⟩
  intro i j ij hj
  have hi := ij.trans hj
  have c : x i < x j := by
    simp only [x,dif_pos hi,dif_pos hj]
    exact g.strictMono ij
  have e := apart _ (hl i hi) _ (hl j hj) (ne i j hi hj ij.ne) _ _ (m i hi) (m j hj)
  unfold Crossing.Split at e
  grind

variable {F : N → Frame} {p : V} {v : ℝ → V} {S : Finset N} {n : ℕ}

theorem list_poles (g : Compass p v) (hp : Packing F)
    (sub : S ⊆ poles F p) (eq : S.card = n) :
    ∃ (r : PoleRow n) (l : Indexing S n), ∀ i, i < n →
      0 ≤ r.start i ∧ r.start i < 4 ∧ Pole p v (F (l.idx i)) (r.start i) := by
  subst n
  exact ordered (fun i t => 0 ≤ t ∧ t < 4 ∧ Pole p v (F i) t)
    (fun _ h => pole_locate g (mem_poles.mp (sub h)))
    (fun _ _ _ _ ne _ _ a b => a.2.2.split b.2.2 (hp ne))

theorem list_bars (g : Compass p v) (hp : Packing F)
    (sub : ∀ i ∈ S, ∃ j : Equiv.Perm I, Polar.C ((F i).reindex j) p)
    (eq : S.card = n) :
    ∃ (r : PoleRow n) (l : Indexing S n) (e : ℕ → ℝ), ∀ i, i < n →
      0 ≤ r.start i ∧ r.start i < 4 ∧ Bar p v (F (l.idx i)) (r.start i) (e i) := by
  subst n
  obtain ⟨r,l,h⟩ := ordered (S := S) (fun i t => ∃ e, 0 ≤ t ∧ t < 4 ∧ Bar p v (F i) t e)
    (fun _ k => bar_locate g (sub _ k)) (by
      rintro i _ j _ ne x y ⟨_,_,_,a⟩ ⟨_,_,_,b⟩
      exact a.gap (hp ne) b.mem)
  choose! e he using h
  exact ⟨r,l,e,he⟩

theorem list_short (g : Compass p v) (hp : Packing F)
    (P : Arc → Prop) (ex : ∀ i ∈ S, ∃ z, P z ∧ Short p v (F i) z) :
    ∃ (r : Family S.card) (l : Indexing S S.card), ∀ i, i < S.card →
      P (r.tr i) ∧ Short p v (F (l.idx i)) (r.tr i) := by
  obtain ⟨l⟩ := indexing S
  letI : Nonempty Arc := ⟨⟨0,0,le_rfl,by norm_num⟩⟩
  choose! z hz ht using fun i hi => ex _ (l.mem i hi)
  choose! e d y using fun i hi => (ht i hi).rep
  have near : ∀ s t, s ≤ t+1 → t ≤ s+1 → 0 ≤ ⟪v s,v t⟫ := by
    obtain ⟨_,w,rfl⟩ := g.2; exact w.near
  refine ⟨⟨p,g.unit,v,near,fun i => (F (l.idx i)).reindex (e i),d,?_,z,y⟩,l,
    fun i hi => ⟨hz i hi,ht i hi⟩⟩
  intro i j hi hj ne
  rw [(permute _ _).1,(permute _ _).1]
  exact hp (l.inj i j hi hj ne)

end Seven
