import Seven.Types
import Seven.Sphere
noncomputable section
open RealInnerProductSpace
namespace Seven.Trim
variable {a b : Frame} {x y w : V}

structure Site (a b : Frame) (w x : V) : Prop where
  unit : ‖x‖ = 1
  left : x ∈ Closed a
  right : x ∈ Closed b
  on : ⟪w,x⟫ = 0

structure Slice (a b : Frame) (w : V) : Prop where
  ne : w ≠ 0
  left : ∀ x ∈ Closed a, x ∉ Strict b → ⟪w,x⟫ ≤ 0
  right : ∀ x ∈ Closed b, x ∉ Strict a → 0 ≤ ⟪w,x⟫
  meet : ∃ x, Site a b w x
  only : ∀ x, Site a b w x → (∀ y, Site a b w y → y = x) → PointOnly a b x

theorem Site.symm (h : Site a b w x) : Site b a (-w) x :=
  ⟨h.unit,h.right,h.left,by rw [inner_neg_left,h.on,neg_zero]⟩

theorem Slice.symm (s : Slice a b w) : Slice b a (-w) := by
  obtain ⟨x,hx⟩ := s.meet
  refine ⟨neg_ne_zero.mpr s.ne,fun y h k => ?_,fun y h k => ?_,⟨x,hx.symm⟩,?_⟩
  · rw [inner_neg_left,neg_nonpos]; exact s.right y h k
  · rw [inner_neg_left,neg_nonneg]; exact s.left y h k
  · intro y h k
    exact (s.only y (by simpa using h.symm) (fun z hz => k z hz.symm)).symm

theorem site (h : x ∈ Closed a) (k : x ∈ Closed b) (on : ⟪w,x⟫ = 0) (hn : x ≠ 0) :
    Site a b w (‖x‖⁻¹ • x) := by
  refine ⟨normalized hn,fun i => ?_,fun i => ?_,?_⟩
  · rw [real_inner_smul_right]; exact mul_nonneg (by positivity) (h i)
  · rw [real_inner_smul_right]; exact mul_nonneg (by positivity) (k i)
  · rw [real_inner_smul_right,on,mul_zero]

theorem plain (h : Disjoint (Strict a) (Strict b))
    (m : ∃ x, x ≠ 0 ∧ x ∈ Closed a ∧ x ∈ Closed b) : ∃ w, Slice a b w := by
  obtain ⟨w,hw,ha,hb⟩ := antipodal h.symm
  have eq (x : V) (hx : x ∈ Closed a) (hy : x ∈ Closed b) : ⟪w,x⟫ = 0 := by
    have he := acute hb hx
    rw [inner_neg_left] at he
    exact le_antisymm (by linarith) (acute ha hy)
  obtain ⟨x,hn,hx,hy⟩ := m
  refine ⟨w,hw,fun y h _ => ?_,fun y h _ => acute ha h,
    ⟨_,site hx hy (eq x hx hy) hn⟩,?_⟩
  · simpa only [inner_neg_left,neg_nonneg] using acute hb h
  intro y h k
  refine ⟨h.unit,h.left,h.right,fun z hz ht => ?_⟩
  by_cases he : z = 0
  · exact ⟨0,by simp [he]⟩
  exact ⟨‖z‖,by rw [← k _ (site hz ht (eq z hz ht) he),smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr he),one_smul]⟩

theorem exit (h : a 0 ∈ Strict b) (j : I) (hj : j ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ (∀ i, 0 ≤ ⟪b i,a j⟫ + m*⟪b i,a 0⟫) ∧
      ∃ i, ⟪b i,a j⟫ + m*⟪b i,a 0⟫ = 0 := by
  let f := fun i => -⟪b i,a j⟫ / ⟪b i,a 0⟫
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have g (i : I) : 0 ≤ ⟪b i,a j⟫ + f k * ⟪b i,a 0⟫ := by
    have hl := (div_le_iff₀ (h i)).mp (hk i (Finset.mem_univ _))
    linarith
  refine ⟨f k,?_,g,k,by unfold f; rw [div_mul_cancel₀ _ (h k).ne',add_neg_cancel]⟩
  by_contra! hn
  have u : a j ∈ Closed b := fun i => by linarith [g i,mul_nonpos_of_nonpos_of_nonneg hn (h i).le]
  have d := veryAcute h u (norm_ne_zero_iff.mp (by simp [a.norm_eq_one]))
  rw [a.inner_eq_ite,if_neg hj.symm] at d
  exact lt_irrefl _ d

end Seven.Trim
