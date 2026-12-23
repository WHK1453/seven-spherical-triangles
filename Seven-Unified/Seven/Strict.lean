import Seven.Polar

noncomputable section
open RealInnerProductSpace
namespace Seven.Polar
variable {p x y u v : V} {a b : Frame}

theorem D.degenerate (d : D a p) (ht : ⟪a 2,p⟫ = 0) (hx : x ∈ Closed a)
    (hp : 0 ≤ ⟪p,x⟫) (hn : x ≠ 0) :
    0 < ⟪a 2,x⟫ ∧ ⟪a 2,x⟫ • a 2 = x := by
  have h := hp
  rw [split3 a,ht,zero_mul,add_zero] at h
  apply single_support hx hn
  intro j hj
  have h0 := mul_nonpos_of_nonpos_of_nonneg d.h0.le (hx 0)
  have h1 := mul_nonpos_of_nonpos_of_nonneg d.h1.le (hx 1)
  fin_cases j
  · exact (mul_eq_zero.mp (le_antisymm h0 (by linarith))).resolve_left d.h0.ne
  · exact (mul_eq_zero.mp (le_antisymm h1 (by linarith))).resolve_left d.h1.ne
  · exact (hj rfl).elim

theorem D.separate (d : D a p) (e : D b p) (hu : ‖p‖ = 1)
    (hx : x ∈ Closed a) (hb : -x ∈ Closed b) (hn : x ≠ 0) (hp : 0 ≤ ⟪p,x⟫)
    (hy : y ∈ Closed b) (he : ⟪p,y⟫ = 0) (hy2 : 0 < ⟪b 2,y⟫) :
    (0 < ⟪a 2,p⟫ ∧ (⟪L a p,y⟫ < 0 ∨ ⟪R a p,y⟫ ≤ 0) ∧
      (⟪R a p,y⟫ < 0 ∨ ⟪L a p,y⟫ ≤ 0)) ∨
      (⟪L a p,y⟫ < 0 ∧ ⟪R a p,y⟫ < 0) := by
  let z := x - ⟪p,x⟫ • p
  obtain ⟨hz,z0,z1,strict⟩ := d.projection hu hx hp
  have hxy : ⟪x,y⟫ ≤ 0 := by
    have := acute hb hy
    rwa [inner_neg_left,neg_nonneg] at this
  have hs : ⟪p,x⟫ = 0 → ⟪x,y⟫ < 0 := by
    intro h
    have := common_last hb hy (e.cap hb (neg_ne_zero.mpr hn)
      (by rw [inner_neg_right,h,neg_zero])) hy2
    rwa [inner_neg_left,neg_pos] at this
  have eq : ⟪a 2,p⟫ * ⟪x,y⟫ =
      ⟪a 0,z⟫ * ⟪L a p,y⟫ + ⟪a 1,z⟫ * ⟪R a p,y⟫ := by
    have f := trace_formula a hz y
    rw [inner_sub_left,real_inner_smul_left,he,mul_zero,sub_zero] at f
    exact f
  rcases d.h2.eq_or_lt with ht|ht
  · right
    have hp0 : ⟪p,x⟫ = 0 := le_antisymm (le_of_not_gt fun h => (strict h).2.2.ne ht) hp
    obtain ⟨hu',hw⟩ := d.degenerate ht.symm hx hp hn
    have hh := hs hp0
    rw [← hw,real_inner_smul_left] at hh
    have hv := neg_of_mul_neg_right hh hu'.le
    simp only [L,R,ht.symm,zero_smul,zero_sub,inner_neg_left,real_inner_smul_left,neg_lt_zero]
    exact ⟨mul_pos_of_neg_of_neg d.h0 hv,mul_pos_of_neg_of_neg d.h1 hv⟩
  left
  refine ⟨ht,?_⟩
  have test (ha hd s t : ℝ) (ha0 : 0 ≤ ha) (hd0 : 0 ≤ hd)
      (ef : ⟪a 2,p⟫ * ⟪x,y⟫ = ha*s+hd*t) (hpos : 0 < ⟪p,x⟫ → 0 < hd) :
      s < 0 ∨ t ≤ 0 := by
    by_contra! hh
    have hh1 := mul_nonneg ha0 hh.1
    rcases hp.eq_or_lt with h|h
    · linarith [mul_neg_of_pos_of_neg ht (hs h.symm),mul_nonneg hd0 hh.2.le]
    · linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hxy,mul_pos (hpos h) hh.2]
  exact ⟨test _ _ _ _ z0 z1 eq (fun h => (strict h).2.1),
    test _ _ _ _ z1 z0 (eq.trans (add_comm _ _)) (fun h => (strict h).1)⟩

theorem D.quadrant (d : D a p) (ht : 0 < ⟪a 2,p⟫)
    (hu : ⟪p,u⟫ = 0) (hL : 0 ≤ ⟪L a p,u⟫) (hR : ⟪R a p,u⟫ ≤ 0) :
    0 ≤ ⟪a 0,u⟫ ∧ ⟪a 1,u⟫ ≤ 0 := by
  rw [split3 a] at hu
  simp only [L,R,inner_sub_left,real_inner_smul_left] at hL hR
  constructor
  · by_contra! h
    have u2 : 0 < ⟪a 2,u⟫ := by
      by_contra! h'
      linarith [mul_neg_of_pos_of_neg ht h,mul_nonneg_of_nonpos_of_nonpos d.h0.le h']
    have u1 : ⟪a 1,u⟫ ≤ 0 := by
      by_contra! h'
      linarith [mul_pos ht h',mul_neg_of_neg_of_pos d.h1 u2]
    linarith [mul_pos ht u2,mul_nonneg_of_nonpos_of_nonpos d.h1.le u1,
      mul_pos_of_neg_of_neg d.h0 h]
  · by_contra! h
    have u2 : ⟪a 2,u⟫ < 0 := by
      by_contra! h'
      linarith [mul_pos ht h,mul_nonpos_of_nonpos_of_nonneg d.h1.le h']
    have u0 : 0 ≤ ⟪a 0,u⟫ := by
      by_contra! h'
      linarith [mul_neg_of_pos_of_neg ht h',mul_pos_of_neg_of_neg d.h0 u2]
    linarith [mul_neg_of_pos_of_neg ht u2,mul_nonpos_of_nonpos_of_nonneg d.h0.le u0,
      mul_neg_of_neg_of_pos d.h1 h]

theorem D.contra (d : D a p) (e : D b p) (hu : ‖p‖ = 1)
    (hx : x ∈ Closed a) (hb : -x ∈ Closed b) (hn : x ≠ 0) (hp : 0 ≤ ⟪p,x⟫)
    (hL : 0 ≤ ⟪L a p,u⟫) (hR : 0 ≤ ⟪R a p,v⟫)
    (hu' : u ∈ Closed b ∧ ⟪p,u⟫ = 0 ∧ 0 < ⟪b 2,u⟫)
    (hv' : v ∈ Closed b ∧ ⟪p,v⟫ = 0 ∧ 0 < ⟪b 2,v⟫) : False := by
  have hh := d.separate e hu hx hb hn hp hu'.1 hu'.2.1 hu'.2.2
  have hh' := d.separate e hu hx hb hn hp hv'.1 hv'.2.1 hv'.2.2
  obtain ⟨ht,hh,_⟩ := hh.resolve_right (fun h => h.1.not_ge hL)
  have hh'' := (hh'.resolve_right (fun h => h.2.not_ge hR)).2.2
  obtain ⟨hu0,hu1⟩ := d.quadrant ht hu'.2.1 hL (hh.resolve_left (not_lt.mpr hL))
  have hn' := mul_pos ht (common_last hu'.1 hv'.1 hu'.2.2 hv'.2.2)
  rw [trace_formula a hu'.2.1] at hn'
  exact hn'.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu0
    (hh''.resolve_left (not_lt.mpr hR))) (mul_nonpos_of_nonpos_of_nonneg hu1 hR))

theorem strict_endpoints (d : D a p) (e : D b p) (hu : ‖p‖ = 1)
    (h : Disjoint (Strict a) (Strict b)) :
    (⟪L a p,L b p⟫ < 0 ∨ ⟪R a p,R b p⟫ < 0) ∧
    (⟪L a p,R b p⟫ < 0 ∨ ⟪R a p,L b p⟫ < 0) := by
  obtain ⟨x,hn,hx,hb⟩ := antipodal h
  rcases le_total 0 ⟪p,x⟫ with hp|hp
  · constructor
    · by_contra! hh
      exact d.contra e hu hx hb hn hp hh.1 hh.2 e.left e.right
    · by_contra! hh
      exact d.contra e hu hx hb hn hp hh.1 hh.2 e.right e.left
  · have ht : 0 ≤ ⟪p,-x⟫ := by rw [inner_neg_right]; exact neg_nonneg.mpr hp
    have hs (u v : V) := e.contra (x := -x) (u := u) (v := v) d hu hb (by simpa using hx) (neg_ne_zero.mpr hn) ht
    constructor
    · rw [real_inner_comm (L b p),real_inner_comm (R b p)]
      by_contra! hh
      exact hs _ _ hh.1 hh.2 d.left d.right
    · rw [real_inner_comm (R b p), real_inner_comm (L b p)]
      by_contra! hh
      exact hs _ _ hh.2 hh.1 d.right d.left

end Seven.Polar
