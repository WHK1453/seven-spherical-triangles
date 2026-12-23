import Seven.Octants

noncomputable section
open RealInnerProductSpace
namespace Seven

structure Equi (v : I → V) (q : ℝ) : Prop where
  independent : LinearIndependent ℝ v
  gram : ∀ i j, ⟪v i, v j⟫ = if i = j then 1 else q

def Inside (v : I → V) : Set V :=
  {x | ∃ w : I → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i • v i = x}

def TriPack (v : N → I → V) (q : ℝ) : Prop :=
  (∀ i, Equi (v i) q) ∧ ∀ ⦃i j⦄, i ≠ j → Disjoint (Inside (v i)) (Inside (v j))

def Angle (q : ℝ) := Real.arccos (q / (1 + q))

variable {v : I → V} {q : ℝ}

theorem Equi.row (e : Equi v q) (i : I) :
    ⟪v i, ∑ j, v j⟫ = 1 + 2*q := by
  rw [inner_sum, Fin.sum_univ_three]
  simp only [e.gram]
  fin_cases i <;> simp [show (0:I) ≠ 2 by decide, show (1:I) ≠ 2 by decide] <;> ring

theorem Equi.range (e : Equi v q) : 0 < 1 + 2*q ∧ q < 1 := by
  have hn : ∑ i, v i ≠ 0 := by
    intro h
    have := Fintype.linearIndependent_iff.mp e.independent (fun _ => 1)
      (by simpa using h) 0
    norm_num at this
  have h := real_inner_self_pos.mpr hn
  rw [sum_inner] at h
  simp [e.row, I] at h
  have h' := real_inner_self_pos.mpr (sub_ne_zero.mpr
    (e.independent.injective.ne (show (0:I) ≠ 1 by decide)))
  simp only [inner_sub_left, inner_sub_right, e.gram, if_true, if_false, zero_ne_one, one_ne_zero] at h'
  constructor <;> linarith

theorem Equi.angle (e : Equi v q) (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    InnerProductGeometry.angle (v j - q • v i) (v k - q • v i) = Angle q := by
  obtain ⟨h, h'⟩ := e.range
  have hp : 0 < 1+q := by linarith
  have hu : 0 < 1-q := by linarith
  have hn (s : I) (hs : i ≠ s) : ‖v s - q • v i‖ = Real.sqrt (1-q^2) := by
    rw [norm_eq_sqrt_real_inner]
    congr 1
    simp only [if_true, if_false, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      e.gram, hs, Ne.symm hs]
    ring
  unfold InnerProductGeometry.angle Angle
  rw [hn j ij, hn k ik, Real.mul_self_sqrt (by nlinarith [mul_pos hp hu])]
  congr 1
  simp only [if_true, if_false, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    e.gram, ik, jk, Ne.symm ij]
  rw [show 1-q^2 = (1-q)*(1+q) by ring]
  field_simp
  ring

theorem Equi.right (e : Equi v q) : Angle q = Real.pi/2 ↔ q = 0 := by
  have h : 0 < 1+q := by linarith [e.range.1]
  rw [Angle, Real.arccos_eq_pi_div_two, div_eq_zero_iff]
  simp [h.ne']

theorem Equi.obtuse (e : Equi v q) : Real.pi/2 < Angle q ↔ q < 0 := by
  have h : 0 < 1+q := by linarith [e.range.1]
  constructor
  · intro ht
    by_contra! hn
    exact ht.not_ge (Real.arccos_zero ▸
      Real.arccos_le_arccos (div_nonneg hn h.le) : Real.arccos (q/(1+q)) ≤ Real.pi/2)
  · intro hn
    rw [Angle, ← Real.arccos_zero]
    exact Real.arccos_lt_arccos ((le_div_iff₀ h).mpr (by linarith [e.range.1]))
      (div_neg_of_neg_of_pos hn h) (by norm_num)

theorem Equi.rightFrame (e : Equi v 0) : ∃ b : Frame, ⇑b = v :=
  frame_of (orthonormal_iff_ite.mpr e.gram)

theorem inside_frame (b : Frame) : Inside b = Strict b := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩ i
    simpa [inner_sum, real_inner_smul_right, b.inner_eq_ite] using hw i
  · intro hx
    exact ⟨_, hx, b.sum_repr' x⟩

theorem positive_hull {b : Frame} (h : ∀ i, b i ∈ Inside v) {x : V}
    (hc : x ∈ Closed b) (hn : x ≠ 0) : x ∈ Inside v := by
  choose w hw he using (show ∀ i, ∃ w : I → ℝ, (∀ j, 0 < w j) ∧
    ∑ j, w j • v j = b i from h)
  obtain ⟨k,hk⟩ := pos_coord hc hn
  refine ⟨fun j => ∑ i, ⟪b i,x⟫ * w i j, fun j => ?_, ?_⟩
  · exact Finset.sum_pos' (fun i _ => mul_nonneg (hc i) (hw i j).le)
      ⟨k, Finset.mem_univ _, mul_pos hk (hw k j)⟩
  · simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, he, b.sum_repr']

theorem tilt_parameter (h : 0 < 1+2*q) (hq : q < 0) :
    ∃ t : ℝ, 0 < t ∧ (2*t+3*t^2)*(1+2*q) = -q := by
  have hh : 1 < (1-q)/(1+2*q) := (one_lt_div h).mpr (by linarith)
  let a := Real.sqrt ((1-q)/(1+2*q))
  have ha : 1 < a := by simpa [a] using Real.sqrt_lt_sqrt (by norm_num) hh
  have he : a^2 * (1+2*q) = 1-q := by
    rw [show a^2 = _ from Real.sq_sqrt (show 0 ≤ (1-q)/(1+2*q) by linarith),
      div_mul_cancel₀ _ h.ne']
  refine ⟨(a-1)/3, by linarith, ?_⟩
  linear_combination he / 3

theorem Equi.inscribed (e : Equi v q) (hq : q < 0) :
    ∃ b : Frame, ∀ x ∈ Closed b, x ≠ 0 → x ∈ Inside v := by
  obtain ⟨t, ht, he⟩ := tilt_parameter e.range.1 hq
  let s := ∑ j, v j
  let r := Real.sqrt (1-q)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r^2 = 1-q := Real.sq_sqrt (by linarith)
  have hss : ⟪s,s⟫ = 3*(1+2*q) := by
    unfold s
    rw [sum_inner]
    simp [e.row, I]
    ring
  let z := fun i => v i + t • s
  have hz (i j : I) : ⟪z i,z j⟫ = ⟪v i,v j⟫ - q := by
    simp only [z, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hss, real_inner_comm (v j) s,
      show ⟪v i, s⟫ = _ from e.row i, show ⟪v j,s⟫ = _ from e.row j]
    linear_combination he
  have ho : Orthonormal ℝ (fun i => r⁻¹ • z i) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    rw [real_inner_smul_left, real_inner_smul_right, hz, e.gram]
    split
    · rw [← hr2]
      field_simp
    · ring
  obtain ⟨b,hb⟩ := frame_of ho
  have hv (i : I) : b i ∈ Inside v := by
    rw [hb]
    refine ⟨fun j => r⁻¹ * ((if i = j then 1 else 0) + t), fun j => ?_, ?_⟩
    · dsimp only
      split <;> positivity
    · simp [mul_smul, ← Finset.smul_sum, add_smul, Finset.sum_add_distrib,
        ite_smul, z, s]
  exact ⟨b, fun _ hx hn => positive_hull hv hx hn⟩

end Seven
