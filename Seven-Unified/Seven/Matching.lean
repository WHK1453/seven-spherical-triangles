import Seven.Overlap

noncomputable section
open RealInnerProductSpace
namespace Seven

variable {a b c : Frame} {x n : V}

theorem single_support (hx : x ∈ Closed a) (hn : x ≠ 0)
    (k : I) (h : ∀ j, j ≠ k → ⟪a j,x⟫ = 0) :
    0 < ⟪a k,x⟫ ∧ ⟪a k,x⟫ • a k = x := by
  obtain ⟨i,hi⟩ := pos_coord hx hn
  have he : i = k := by by_contra h'; exact hi.ne' (h _ h')
  subst i
  refine ⟨hi, ?_⟩
  have e := a.sum_repr' x
  rw [Finset.sum_eq_single k] at e
  · exact e
  · intro j _ hj
    rw [h j hj,zero_smul]
  · simp

theorem in_both (h : Special a b) (hn : n ∈ Closed b) (hn0 : n ≠ 0) :
    ∃ i, 0 < ⟪a i,n⟫ := by
  obtain ⟨x,hx,hy⟩ := h.overlap
  have hp := veryAcute hy hn hn0
  by_contra! ht
  rw [← a.sum_inner_mul_inner] at hp
  apply hp.not_ge
  exact Finset.sum_nonpos fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (by rw [real_inner_comm]; exact (hx j).le) (ht j)

theorem apart_edge (h : Special a b) (hn : n ∈ Closed b)
    (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hj : ⟪a j,n⟫ < 0) : 0 ≤ ⟪a k,n⟫ ∧ (⟪a k,n⟫ = 0 → a k ∈ Closed b) := by
  have all : ∀ l : I, l ≠ i → l ≠ j → l = k := by
    intro l li lj
    have hh : ∀ i j k l : I, i ≠ j → i ≠ k → j ≠ k → l ≠ i → l ≠ j → l = k := by decide
    exact hh i j k l ij ik jk li lj
  obtain ⟨w,hw,ha,hb,hi⟩ := h.touches i
  have aux (hk : ⟪a k,n⟫ ≤ 0) : 0 < ⟪a k,w⟫ ∧ ⟪a k,n⟫ = 0 ∧ a k ∈ Closed b := by
    have e := acute hb hn
    rw [← a.sum_inner_mul_inner] at e
    have h0 (l : I) (_ : l ∈ Finset.univ) :
        ⟪w,a l⟫ * ⟪a l,n⟫ ≤ 0 := by
      rw [real_inner_comm (a l) w]
      by_cases li : l = i
      · rw [li,hi,zero_mul]
      apply mul_nonpos_of_nonneg_of_nonpos (ha l)
      by_cases lj : l = j
      · rw [lj]; exact hj.le
      rw [all l li lj]; exact hk
    have z (l : I) : ⟪a l,w⟫ * ⟪a l,n⟫ = 0 := by
      rw [real_inner_comm w (a l)]
      by_contra hz
      exact e.not_gt (Finset.sum_neg' h0
        ⟨l,Finset.mem_univ _,lt_of_le_of_ne (h0 l (Finset.mem_univ _)) hz⟩)
    have zj := (mul_eq_zero.mp (z j)).resolve_right hj.ne
    obtain ⟨hp,he⟩ := single_support ha hw k (by
      intro l hl
      by_cases li : l = i
      · rwa [li]
      by_cases lj : l = j
      · rwa [lj]
      exact (hl (all l li lj)).elim)
    refine ⟨hp,(mul_eq_zero.mp (z k)).resolve_left hp.ne',?_⟩
    intro l
    have hh := hb l
    rw [← he,real_inner_smul_right] at hh
    exact nonneg_of_mul_nonneg_right hh hp
  exact ⟨le_of_not_gt fun hk => hk.ne (aux hk.le).2.1, fun hk => (aux hk.le).2.2⟩

theorem Special.forceVertex (h : Special a b) (hn : n ∈ Closed b)
    (i k : I) (hi : ⟪a i,n⟫ < 0) (hk : ⟪a k,n⟫ = 0)
    (hb : a k ∈ Closed b) : Vertex b (a k) := by
  obtain ⟨j,hj,hj',_⟩ := Chart.signs h k
  have h0 := le_antisymm hj (hb j)
  have hneg : ∃ l, l ≠ j ∧ ⟪b l,a k⟫ = 0 := by
    by_contra! hh
    have eq : ⟪a k,n⟫ = ∑ l, ⟪a k,b l⟫ * ⟪b l,n⟫ :=
      (b.sum_inner_mul_inner _ _).symm
    rw [eq] at hk
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => mul_nonneg (show 0 ≤ ⟪a k,b l⟫ by rw [real_inner_comm]; exact hb l)
        (hn l))).mp hk
    have hn' : n ≠ 0 := by rintro rfl; simp at hi
    obtain ⟨hp,he⟩ := single_support hn hn' j (by
      intro l hl
      exact (mul_eq_zero.mp (hz l (Finset.mem_univ _))).resolve_left
        (by rw [real_inner_comm]; exact hh l hl))
    have hi' : i ≠ k := by rintro rfl; linarith
    rw [← he, real_inner_smul_right,real_inner_comm (b j) (a i)] at hi
    exact hi.not_ge (mul_nonneg hp.le (hj' i hi'))
  obtain ⟨l,hl,hl'⟩ := hneg
  have hkn : a k ≠ 0 := by simpa [a.norm_eq_one] using
    (norm_ne_zero_iff (a := a k)).mp (by rw [a.norm_eq_one]; norm_num)
  obtain ⟨t,ht⟩ := pos_coord hb hkn
  have tj : t ≠ j := by rintro rfl; linarith
  have tl : t ≠ l := by rintro rfl; linarith
  obtain ⟨_,he⟩ := single_support hb hkn t (by
    intro r hr
    have hh : ∀ j l t r : I, l ≠ j → t ≠ j → t ≠ l → r ≠ t → r = j ∨ r = l := by decide
    rcases hh j l t r hl tj tl hr with e|e
    · rwa [e]
    · rwa [e])
  have hu := congrArg norm he
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, b.norm_eq_one, a.norm_eq_one, mul_one] at hu
  rw [hu,one_smul] at he
  exact ⟨t,he⟩

theorem special_matching (h : Special a b) (g : Special a c)
    (hbc : Disjoint (Strict b) (Strict c)) :
    ∃ p, Vertex a p ∧ Vertex b p ∧ Vertex c p := by
  obtain ⟨n,hn,hb,hc⟩ := antipodal hbc
  obtain ⟨i,hi⟩ := in_both h hb hn
  obtain ⟨j,hj⟩ := in_both g hc (neg_ne_zero.mpr hn)
  have hj' : ⟪a j,n⟫ < 0 := by rwa [inner_neg_right,neg_pos] at hj
  have hi' : ⟪a i,-n⟫ < 0 := by rwa [inner_neg_right,neg_neg_iff_pos]
  have ij : i ≠ j := by rintro rfl; linarith
  have ex : ∀ i j : I, ∃ k : I, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k,ik,jk⟩ := ex i j
  obtain ⟨hk,eb⟩ := apart_edge h hb i j k ij ik jk hj'
  obtain ⟨hk',ec⟩ := apart_edge g hc j i k ij.symm jk ik hi'
  rw [inner_neg_right] at hk'
  have ez : ⟪a k,n⟫ = 0 := by linarith
  have ez' : ⟪a k,-n⟫ = 0 := by rw [inner_neg_right,ez,neg_zero]
  exact ⟨a k,⟨k,rfl⟩,h.forceVertex hb j k hj' ez (eb ez),
    g.forceVertex hc i k hi' ez' (ec ez')⟩

end Seven
