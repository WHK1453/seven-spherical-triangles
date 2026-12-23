import Seven.Trace

noncomputable section
open RealInnerProductSpace
namespace Seven.Polar
variable {a b : Frame} {p x y : V}

theorem D.width (d : D a p) : 0 < ⟪L a p,R a p⟫ :=
  common_last d.left.1 d.right.1 d.left.2.2 d.right.2.2

theorem D.interior (d : D a p) (h : 0 < ⟪a 2,p⟫) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    t • L a p + u • R a p ∈ Strict a := by
  intro i
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  by_cases i0 : i = 0
  · have hl : 0 < ⟪a i,L a p⟫ := by
      rw [i0,L,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
        a.inner_eq_ite,a.inner_eq_ite,if_pos rfl,if_neg (by decide : (0 : I) ≠ 2)]
      simpa using h
    exact add_pos_of_pos_of_nonneg (mul_pos ht hl) (mul_nonneg hu.le (d.right.1 i))
  by_cases i1 : i = 1
  · have hr : 0 < ⟪a i,R a p⟫ := by
      rw [i1,R,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
        a.inner_eq_ite,a.inner_eq_ite,if_pos rfl,if_neg (by decide : (1 : I) ≠ 2)]
      simpa using h
    exact add_pos_of_nonneg_of_pos (mul_nonneg ht.le (d.left.1 i)) (mul_pos hu hr)
  have i2 : i = 2 := by fin_cases i <;> first | rfl | exact (i0 rfl).elim | exact (i1 rfl).elim
  rw [i2]
  exact add_pos (mul_pos ht d.left.2.2) (mul_pos hu d.right.2.2)

theorem D.south (d : D a p) (hn : y ≠ 0) (he : ⟪p,y⟫ = 0) :
    (∃ t : ℝ, t < 0 ∧ y + t • p ∈ Closed a) ↔ 0 ≤ ⟪L a p,y⟫ ∧ 0 ≤ ⟪R a p,y⟫ := by
  constructor
  · rintro ⟨t,_,ht⟩
    exact d.range.mp ⟨t,ht⟩
  intro h
  obtain ⟨t,ht⟩ := d.range.mpr h
  rcases lt_or_ge t 0 with h0|h0
  · exact ⟨t,h0,ht⟩
  have hy : y ∈ Closed a := by
    have f (i : I) (hi : ⟪a i,p⟫ < 0) : 0 ≤ ⟪a i,y⟫ := by
      have g := ht i
      rw [inner_add_right,real_inner_smul_right] at g
      linarith [mul_nonpos_of_nonneg_of_nonpos h0 hi.le]
    have h1 := f 0 d.h0
    have h2 := f 1 d.h1
    intro i
    fin_cases i
    · exact h1
    · exact h2
    change 0 ≤ ⟪a 2,y⟫
    rcases d.h2.eq_or_lt with hz|hz
    · have h3 := ht 2
      rwa [inner_add_right,real_inner_smul_right,← hz,mul_zero,add_zero] at h3
    apply nonneg_of_mul_nonneg_right _ hz
    rw [split3 a] at he
    linarith [mul_nonpos_of_nonpos_of_nonneg d.h0.le h1,
      mul_nonpos_of_nonpos_of_nonneg d.h1.le h2]
  obtain ⟨s,hs,hc⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < s)
    (d.step hy hn he)).exists
  exact ⟨-s,neg_neg_of_pos hs,by rw [neg_smul,← smul_neg]; exact strict_closed hc⟩

def M (a : Frame) (p : V) : V := ⟪a 1,p⟫ • a 0 - ⟪a 0,p⟫ • a 1

theorem C.ortho (c : C a p) (hu : ‖p‖ = 1) :
    ⟪p,M a p⟫ = 0 ∧ ⟪a 2,M a p⟫ = 0 ∧ ‖M a p‖ = 1 ∧ M a p ∈ Closed a := by
  have coords (i : I) : ⟪a i,M a p⟫ = ⟪a 1,p⟫ * (if i = 0 then 1 else 0) -
      ⟪a 0,p⟫ * (if i = 1 then 1 else 0) := by
    rw [M,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      a.inner_eq_ite,a.inner_eq_ite]
  have h0 : ⟪a 0,M a p⟫ = ⟪a 1,p⟫ := by simp [coords]
  have h1 : ⟪a 1,M a p⟫ = -⟪a 0,p⟫ := by simp [coords]
  have h2 : ⟪a 2,M a p⟫ = 0 := by
    rw [coords,if_neg (by decide : (2:I) ≠ 0),if_neg (by decide : (2:I) ≠ 1)]
    ring
  refine ⟨?_,h2,?_,fun i => ?_⟩
  · rw [split3 a,h0,h1,h2]
    ring
  · have h := split3 a p p
    rw [real_inner_self_eq_norm_sq,hu,c.h2] at h
    have h' := split3 a (M a p) (M a p)
    rw [real_inner_self_eq_norm_sq,h0,h1,h2] at h'
    nlinarith [norm_nonneg (M a p)]
  · rw [coords]
    split_ifs <;> linarith [c.h0,c.h1]

theorem C.horizontal (c : C a p) (hu : ‖p‖ = 1) (he : ⟪p,y⟫ = 0) :
    y = ⟪M a p,y⟫ • M a p + ⟪a 2,y⟫ • a 2 := by
  have h := split3 a p p
  rw [real_inner_self_eq_norm_sq,hu,c.h2] at h
  rw [split3 a,c.h2] at he
  have j : ⟪a 0,y⟫ = ⟪M a p,y⟫ * ⟪a 1,p⟫ := by
    rw [M,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    linear_combination ⟪a 0,y⟫ * h + ⟪a 0,p⟫ * he
  have k : ⟪a 1,y⟫ = -⟪M a p,y⟫ * ⟪a 0,p⟫ := by
    rw [M,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    linear_combination ⟪a 1,y⟫ * h + ⟪a 1,p⟫ * he
  calc
    y = ∑ i, ⟪a i,y⟫ • a i := (a.sum_repr' y).symm
    _ = _ := by rw [Fin.sum_univ_three,j,k,M]; module

theorem C.range (c : C a p) (hu : ‖p‖ = 1) (he : ⟪p,y⟫ = 0) :
    (∃ t : ℝ, y + t • p ∈ Closed a) ↔ y ∈ Closed a := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨hm,_,_,hc⟩ := c.ortho hu
    have h := acute hc ht
    rw [inner_add_right,real_inner_smul_right,real_inner_comm p,hm,mul_zero,add_zero] at h
    have hz := ht 2
    rw [inner_add_right,real_inner_smul_right,c.h2,mul_zero,add_zero] at hz
    intro i
    rw [c.horizontal hu he,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact add_nonneg (mul_nonneg h (hc _)) (mul_nonneg hz (vertex_closed a 2 i))
  · exact fun h => ⟨0,by simpa using h⟩

theorem C.trace_iff (c : C a p) (hu : ‖p‖ = 1) :
    y ∈ Closed a ∧ ⟪p,y⟫ = 0 ↔
    ∃ t u : ℝ, 0 ≤ t ∧ 0 ≤ u ∧ y = t • M a p + u • a 2 := by
  obtain ⟨hm,_,_,hc⟩ := c.ortho hu
  constructor
  · exact fun h => ⟨_,_,acute hc h.1,h.1 2,c.horizontal hu h.2⟩
  rintro ⟨t,u,ht,hz,rfl⟩
  constructor
  · intro i
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact add_nonneg (mul_nonneg ht (hc i)) (mul_nonneg hz (vertex_closed a 2 i))
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hm,real_inner_comm (a 2),c.h2]
    ring

theorem C.interior (c : C a p) {t u : ℝ} (ht : 0 < t) (hz : 0 < u) :
    t • M a p + u • a 2 ∈ Strict a := by
  intro i
  simp only [M,inner_add_right,inner_sub_right,real_inner_smul_right,a.inner_eq_ite]
  fin_cases i <;> simp [show (2 : I) ≠ 0 by decide,show (2 : I) ≠ 1 by decide,
    show (0 : I) ≠ 2 by decide,show (1 : I) ≠ 2 by decide] <;>
    first | exact mul_pos ht c.h1 | exact hz | nlinarith [mul_neg_of_pos_of_neg ht c.h0]

theorem D.avoid (d : D a p) (hn : y ≠ 0) (he : ⟪p,y⟫ = 0)
    (h : Disjoint (Strict a) (Strict b)) {i : I} (hb : b i = -p) (hy : EdgeAt b y i) :
    ¬(0 ≤ ⟪L a p,y⟫ ∧ 0 ≤ ⟪R a p,y⟫) := by
  intro hh
  obtain ⟨t,ht,hx⟩ := (d.south hn he).mpr hh
  apply Set.disjoint_left.mp (mixed h.symm) _ hx
  intro j
  rw [inner_add_right,real_inner_smul_right]
  by_cases e : j = i
  · rw [e,hy.1,hb,inner_neg_left,real_inner_self_eq_norm_sq]
    have hn' : ‖p‖ = 1 := by simpa [hb] using b.norm_eq_one i
    rw [hn']
    linarith
  have ho := b.inner_eq_ite j i
  rw [hb,inner_neg_right,if_neg e,neg_eq_zero] at ho
  rw [ho,mul_zero,add_zero]
  exact hy.2 j e

theorem C.avoid (c : C a p) (hu : ‖p‖ = 1) (he : ⟪p,y⟫ = 0)
    (h : Disjoint (Strict a) (Strict b)) {i : I} (hb : b i = p ∨ b i = -p)
    (hy : EdgeAt b y i) : ¬∃ t : ℝ, y + t • p ∈ Closed a := by
  intro hh
  have hn := hy.opposite ((c.range hu he).mp hh) h.symm
  rcases hb with e|e
  · have h1 := hn 1
    rw [e,inner_neg_right] at h1
    linarith [c.h1]
  · have h0 := hn 0
    rw [e,neg_neg] at h0
    linarith [c.h0]

end Seven.Polar
