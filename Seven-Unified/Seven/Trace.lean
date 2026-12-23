import Seven.Strict

noncomputable section
open RealInnerProductSpace
namespace Seven.Polar
variable {a b : Frame} {p x y : V}

theorem D.trace_decomp (d : D a p) (hx : x ∈ Closed a) (he : ⟪p,x⟫ = 0) :
    ∃ t u : ℝ, 0 ≤ t ∧ 0 ≤ u ∧ x = t • L a p + u • R a p := by
  by_cases hn : x = 0
  · exact ⟨0,0,by norm_num,by norm_num,by simp [hn]⟩
  rcases d.h2.eq_or_lt with h|h
  · obtain ⟨ht,ht'⟩ := d.degenerate h.symm hx he.ge hn
    refine ⟨⟪a 2,x⟫ / (-⟪a 0,p⟫),0, (div_pos ht (neg_pos.mpr d.h0)).le, le_rfl,?_⟩
    rw [zero_smul,add_zero,L,← h,zero_smul,zero_sub,← neg_smul,smul_smul,
      div_mul_cancel₀ _ (neg_pos.mpr d.h0).ne',ht']
  · refine ⟨⟪a 0,x⟫ / ⟪a 2,p⟫, ⟪a 1,x⟫ / ⟪a 2,p⟫, div_nonneg (hx _) h.le,
      div_nonneg (hx _) h.le, ?_⟩
    apply ext_inner_right ℝ
    intro y
    rw [inner_add_left, real_inner_smul_left,real_inner_smul_left]
    field_simp
    linear_combination trace_formula a he y

theorem D.trace_iff (d : D a p) :
    x ∈ Closed a ∧ ⟪p,x⟫ = 0 ↔
    ∃ t u : ℝ, 0 ≤ t ∧ 0 ≤ u ∧ x = t • L a p + u • R a p := by
  constructor
  · exact fun h => d.trace_decomp h.1 h.2
  rintro ⟨t,u,ht,hu,rfl⟩
  constructor
  · intro i
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact add_nonneg (mul_nonneg ht (d.left.1 i)) (mul_nonneg hu (d.right.1 i))
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,d.left.2.1,d.right.2.1]
    ring

theorem D.range (d : D a p) :
    (∃ t : ℝ, y + t • p ∈ Closed a) ↔ 0 ≤ ⟪L a p,y⟫ ∧ 0 ≤ ⟪R a p,y⟫ := by
  constructor
  · rintro ⟨t,ht⟩
    have h := acute d.left.1 ht
    have k := acute d.right.1 ht
    rw [inner_add_right,real_inner_smul_right,real_inner_comm p,d.left.2.1,mul_zero,add_zero] at h
    rw [inner_add_right,real_inner_smul_right,real_inner_comm p,d.right.2.1,mul_zero,add_zero] at k
    exact ⟨h,k⟩
  rintro ⟨hl,hr⟩
  rcases d.h2.eq_or_lt with h|h
  · have h2 : 0 ≤ ⟪a 2,y⟫ := by
      rw [L,← h,zero_smul,zero_sub,inner_neg_left,real_inner_smul_left,← neg_mul] at hl
      exact nonneg_of_mul_nonneg_right hl (neg_pos.mpr d.h0)
    let t := min (⟪a 0,y⟫ / (-⟪a 0,p⟫)) (⟪a 1,y⟫ / (-⟪a 1,p⟫))
    have g := (le_div_iff₀ (neg_pos.mpr d.h0)).mp
      (show t ≤ ⟪a 0,y⟫ / (-⟪a 0,p⟫) from min_le_left _ _)
    have k := (le_div_iff₀ (neg_pos.mpr d.h1)).mp
      (show t ≤ ⟪a 1,y⟫ / (-⟪a 1,p⟫) from min_le_right _ _)
    refine ⟨t,fun i => ?_⟩
    rw [inner_add_right,real_inner_smul_right]
    fin_cases i
    · change 0 ≤ ⟪a 0,y⟫ + t * ⟪a 0,p⟫
      linarith
    · change 0 ≤ ⟪a 1,y⟫ + t * ⟪a 1,p⟫
      linarith
    · change 0 ≤ ⟪a 2,y⟫ + t * ⟪a 2,p⟫
      rw [← h,mul_zero,add_zero]; exact h2
  · simp only [L,R,inner_sub_left,real_inner_smul_left] at hl hr
    refine ⟨-⟪a 2,y⟫ / ⟪a 2,p⟫,fun i => ?_⟩
    rw [inner_add_right,real_inner_smul_right]
    field_simp
    fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;> linarith

theorem D.polar_opposite (d : D a p) (hu : ‖p‖ = 1) (hp : Vertex b (-p))
    (h : Disjoint (Strict a) (Strict b)) :
    ∃ y : V, y ≠ 0 ∧ ⟪p,y⟫ = 0 ∧ y ∈ Closed a ∧ -y ∈ Closed b := by
  obtain ⟨x,hn,hx,hb⟩ := antipodal h
  obtain ⟨i,hi⟩ := hp
  have hh := hb i
  rw [hi,inner_neg_left,inner_neg_right,neg_neg] at hh
  let y := x - ⟪p,x⟫ • p
  obtain ⟨he,h0,h1,hs⟩ := d.projection hu hx hh
  have hh' : y ∈ Closed a := by
    intro j
    fin_cases j
    · exact h0
    · exact h1
    · change 0 ≤ ⟪a 2,y⟫
      rcases d.h2.eq_or_lt with ht|ht
      · unfold y
        rw [inner_sub_right,real_inner_smul_right,← ht,mul_zero,sub_zero]
        exact hx 2
      apply nonneg_of_mul_nonneg_right _ ht
      rw [split3 a] at he
      linarith [mul_nonpos_of_nonpos_of_nonneg d.h0.le h0,
        mul_nonpos_of_nonpos_of_nonneg d.h1.le h1]
  have hy : y ≠ 0 := by
    rcases hh.eq_or_lt with ht|ht
    · simpa [y,← ht] using hn
    intro hz
    have h' : 0 < ⟪a 0,y⟫ := (hs ht).1
    simp [hz] at h'
  refine ⟨y,hy,he,hh',fun j => ?_⟩
  by_cases e : j = i
  · rw [e,hi,inner_neg_right,inner_neg_left,he,neg_zero,neg_zero]
  have hj := b.inner_eq_ite j i
  rw [hi,inner_neg_right,if_neg e,neg_eq_zero] at hj
  unfold y
  rw [inner_neg_right,inner_sub_right,real_inner_smul_right,hj,mul_zero,sub_zero,
    ← inner_neg_right]
  exact hb j

structure C (b : Frame) (p : V) : Prop where
  h0 : ⟪b 0,p⟫ < 0
  h1 : 0 < ⟪b 1,p⟫
  h2 : ⟪b 2,p⟫ = 0

theorem C.contact (c : C b p) (d : D a p) (h : Disjoint (Strict a) (Strict b))
    (hu : ‖x‖ = 1) (ha : x ∈ Closed a) (hb : x ∈ Closed b) (hp : ⟪p,x⟫ = 0) :
    b 2 = x := by
  have h0 : ⟪b 0,x⟫ = 0 := by
    by_contra hn
    have hx := lt_of_le_of_ne (hb 0) (Ne.symm hn)
    have h1 : 0 < ⟪b 1,x⟫ := by
      by_contra! he
      have hp' := hp
      rw [split3 b,c.h2] at hp'
      linarith [mul_neg_of_neg_of_pos c.h0 hx,mul_nonpos_of_nonneg_of_nonpos c.h1.le he]
    have ht : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), x + t • (-p) ∈ Closed b := by
      apply Filter.eventually_all.mpr
      intro i
      by_cases e : i = 2
      · filter_upwards with t
        rw [e,inner_add_right,real_inner_smul_right,inner_neg_right,c.h2,neg_zero,
          mul_zero,add_zero]
        exact hb _
      have hy : 0 < ⟪b i,x⟫ := by fin_cases i; exact hx; exact h1; exact (e rfl).elim
      have hc : Continuous (fun t : ℝ => ⟪b i, x + t • (-p)⟫) :=
        continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
      filter_upwards [(hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
        (lt_mem_nhds (show 0 < ⟪b i,x + (0:ℝ) • (-p)⟫ by simpa using hy))] with t hh
      exact le_of_lt hh
    have nx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    obtain ⟨t,ht,hu'⟩ := ((d.step ha nx hp).and ht).exists
    exact Set.disjoint_left.mp (mixed h) ht hu'
  rw [split3 b,h0,c.h2,mul_zero,zero_mul,zero_add,add_zero] at hp
  have h1 := (mul_eq_zero.mp hp).resolve_left c.h1.ne'
  apply unit_of_support hb hu
  intro j hj
  fin_cases j
  · exact h0
  · exact h1
  · exact (hj rfl).elim

end Seven.Polar
