import Seven.Slice
noncomputable section
open RealInnerProductSpace
namespace Seven.Trim
variable {a b : Frame}

theorem corner (h : a 0 ∈ Strict b) : ∃ w, Slice a b w := by
  obtain ⟨m,hm,gm,i,hi⟩ := exit h 1 (by decide)
  obtain ⟨n,hn,gn,j,hj⟩ := exit h 2 (by decide)
  let w := a 0 - m • a 1 - n • a 2
  have form (x : V) : ⟪w,x⟫ = ⟪a 0,x⟫ - m*⟪a 1,x⟫ - n*⟪a 2,x⟫ := by
    simp only [w,inner_sub_left,real_inner_smul_left]
  have key (k : I) (x : V) :
      ⟪b k,x⟫ = ⟪b k,a 0⟫*⟪w,x⟫ + (⟪b k,a 1⟫+m*⟪b k,a 0⟫)*⟪a 1,x⟫ +
        (⟪b k,a 2⟫+n*⟪b k,a 0⟫)*⟪a 2,x⟫ := by
    rw [← a.sum_inner_mul_inner (b k) x,Fin.sum_univ_three,form]
    ring
  let X := a 1 + m • a 0
  let Y := a 2 + n • a 0
  have x0 : ⟪a 0,X⟫ = m := by simp [X,inner_add_right,real_inner_smul_right,a.inner_eq_ite]
  have x1 : ⟪a 1,X⟫ = 1 := by simp [X,inner_add_right,real_inner_smul_right,a.inner_eq_ite]
  have x2 : ⟪a 2,X⟫ = 0 := by
    simp [X,inner_add_right,real_inner_smul_right,a.inner_eq_ite,
      show (2:I) ≠ 1 by decide,show (2:I) ≠ 0 by decide]
  have y0 : ⟪a 0,Y⟫ = n := by
    simp [Y,inner_add_right,real_inner_smul_right,a.inner_eq_ite,show (0:I) ≠ 2 by decide]
  have y1 : ⟪a 1,Y⟫ = 0 := by
    simp [Y,inner_add_right,real_inner_smul_right,a.inner_eq_ite,show (1:I) ≠ 2 by decide]
  have y2 : ⟪a 2,Y⟫ = 1 := by
    simp [Y,inner_add_right,real_inner_smul_right,a.inner_eq_ite,show (2:I) ≠ 0 by decide]
  have nx : X ≠ 0 := by intro e; simp [e] at x1
  have ny : Y ≠ 0 := by intro e; simp [e] at y2
  have ax : X ∈ Closed a := by
    intro k; fin_cases k
    · exact x0.symm ▸ hm.le
    · exact x1.symm ▸ zero_le_one
    · exact x2.ge
  have ay : Y ∈ Closed a := by
    intro k; fin_cases k
    · exact y0.symm ▸ hn.le
    · exact y1.ge
    · exact y2.symm ▸ zero_le_one
  have bx : X ∈ Closed b := by
    intro k; unfold X; rw [inner_add_right,real_inner_smul_right]; exact gm k
  have by' : Y ∈ Closed b := by
    intro k; unfold Y; rw [inner_add_right,real_inner_smul_right]; exact gn k
  have sx := site ax bx (show ⟪w,X⟫ = 0 by rw [form,x0,x1,x2];ring) nx
  have sy := site ay by' (show ⟪w,Y⟫ = 0 by rw [form,y0,y1,y2];ring) ny
  refine ⟨w,?_,?_,?_,⟨_,sx⟩,?_⟩
  · have e : ⟪w,a 0⟫ = 1 := by simp [form,a.inner_eq_ite,show (2:I) ≠ 0 by decide]
    intro he; simp [he] at e
  · intro x hx hk
    by_contra! hg
    apply hk
    intro k
    rw [key]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (h k) hg)
      (mul_nonneg (gm k) (hx 1))) (mul_nonneg (gn k) (hx 2))
  · intro x hx hk
    by_contra! hg
    have nz : x ≠ 0 := by intro e; simp [e] at hg
    apply hk
    intro k
    fin_cases k
    · exact veryAcute h hx nz
    · have z := hx j
      rw [key,hj,zero_mul,add_zero] at z
      exact pos_of_mul_pos_right (by linarith [mul_neg_of_pos_of_neg (h j) hg] :
        0 < (⟪b j,a 1⟫ + m * ⟪b j,a 0⟫) * ⟪a 1,x⟫) (gm j)
    · have z := hx i
      rw [key,hi,zero_mul,add_zero] at z
      exact pos_of_mul_pos_right (by linarith [mul_neg_of_pos_of_neg (h i) hg] :
        0 < (⟪b i,a 2⟫ + n * ⟪b i,a 0⟫) * ⟪a 2,x⟫) (gn i)
  · intro x _ k
    have e := congrArg (fun z => ⟪a 1,z⟫) ((k _ sx).trans (k _ sy).symm)
    simp only [real_inner_smul_right,x1,y1,mul_one,mul_zero] at e
    exact ((inv_pos.mpr (norm_pos_iff.mpr nx)).ne' e).elim

end Seven.Trim
