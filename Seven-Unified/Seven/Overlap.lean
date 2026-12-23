import Seven.Pattern
import Seven.Bounds

noncomputable section
open RealInnerProductSpace
namespace Seven

structure Special (a b : Frame) : Prop where
  overlap : ∃ x, x ∈ Strict a ∧ x ∈ Strict b
  left : ∀ i, a i ∉ Strict b
  right : ∀ j, b j ∉ Strict a

variable {a b c : Frame}
theorem Special.symm (h : Special a b) : Special b a :=
  ⟨by obtain ⟨x,hx,hy⟩ := h.overlap; exact ⟨x,hy,hx⟩, h.right,h.left⟩

namespace Chart

def sign (x : ℝ) : S := if x < 0 then .n else if x = 0 then .z else .p

@[simp] theorem sign_p (x : ℝ) : sign x = .p ↔ 0 < x := by
  unfold sign; split_ifs <;> simp <;> grind
@[simp] theorem sign_z (x : ℝ) : sign x = .z ↔ x = 0 := by
  unfold sign; split_ifs <;> simp <;> grind
@[simp] theorem sign_n (x : ℝ) : sign x = .n ↔ x < 0 := by
  unfold sign; split_ifs <;> simp <;> grind

def mat (a b : Frame) (i j : I) := sign ⟪b j,a i⟫

theorem transpose (a b : Frame) : tr (mat a b) = mat b a := by
  funext i j
  simp only [tr,mat, real_inner_comm (a j)]

theorem balanced (h : Special a b) (i : I) : bal (mat a b i) := by
  obtain ⟨x,hx,hy⟩ := h.overlap
  simp [bal, some_iff,mat]
  constructor
  · by_contra! hn
    have ht := hx i
    rw [← b.sum_inner_mul_inner] at ht
    exact ht.not_ge (Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonpos_of_nonneg (by rw [real_inner_comm]; exact hn j) (hy j).le)
  · by_contra! hn
    exact h.left i hn

theorem ortho (a b : Frame) (i j : I) (h : i ≠ j) :
    orth (mat a b i) (mat a b j) := by
  let f (k : I) := ⟪b k,a i⟫ * ⟪b k,a j⟫
  have he : ∑ k, f k = 0 := by
    simp only [f, real_inner_comm (a i), b.sum_inner_mul_inner, a.inner_eq_ite, if_neg h]
  have h0 : (∃ k, f k < 0) ↔ ∃ k, 0 < f k := by
    constructor
    · rintro ⟨k,hk⟩
      by_contra! hn
      exact (Finset.sum_neg' (s := Finset.univ) (fun j _ => hn j)
        ⟨k,Finset.mem_univ _,hk⟩).ne he
    · rintro ⟨k,hk⟩
      by_contra! hn
      exact (Finset.sum_pos' (s := Finset.univ) (fun j _ => hn j)
        ⟨k,Finset.mem_univ _,hk⟩).ne' he
  unfold orth
  rw [beq_iff_eq, Bool.eq_iff_iff]
  simpa [some_iff, mat, f, mul_neg_iff, mul_pos_iff, or_comm] using h0

theorem good (h : Special a b) : side (mat a b) := by
  simp only [side, Bool.and_eq_true,every_iff]
  exact ⟨balanced h,⟨ortho a b _ _ (by decide),ortho a b _ _ (by decide)⟩,
    ortho a b _ _ (by decide)⟩

theorem sparse (h : Special a b) (i : I) (hs : ¬ rich (mat a b i)) :
    ∑ j, ⟪b j,a i⟫ < 1 := by
  have ht := balanced h i
  simp [bal,some_iff,mat] at ht
  obtain ⟨k,hk⟩ := ht.1
  simp [rich,every_iff,some_iff,mat] at hs
  obtain ⟨⟨l,hl⟩,hu⟩ := hs
  have neq : k ≠ l := by rintro rfl; linarith
  calc
    _ < ∑ j : I, (if k = j then (1:ℝ) else 0) := by
      apply Finset.sum_lt_sum
      · intro j _
        split
        · have u := abs_real_inner_le_norm (b j) (a i)
          rw [b.norm_eq_one, a.norm_eq_one, mul_one] at u
          exact (abs_le.mp u).2
        · exact hu k j (by assumption) hk
      · exact ⟨l,Finset.mem_univ _,by rw [if_neg neq]; exact hl⟩
    _ = 1 := by simp

theorem deficit (h : Special a b) {x : V} (hx : x ∈ Strict a)
    (hs : ¬ someI (fun i => rich (mat a b i))) :
    ∑ j, ⟪b j,x⟫ < ∑ i, ⟪a i,x⟫ := by
  rw [some_iff,not_exists] at hs
  calc
    _ = ∑ i, (∑ j, ⟪b j,a i⟫) * ⟪a i,x⟫ := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [a.sum_inner_mul_inner]
    _ < _ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      mul_lt_of_lt_one_left (hx i) (sparse h i (hs i))

theorem signs (h : Special a b) (i : I) :
    ∃ j, ⟪b j,a i⟫ ≤ 0 ∧ (∀ k, k ≠ i → 0 ≤ ⟪b j,a k⟫) ∧
      (⟪b j,a i⟫ = 0 ∨ ∀ k, k ≠ j → 0 ≤ ⟪b k,a i⟫) := by
  obtain ⟨x,hx,hy⟩ := h.overlap
  have hh := solve (mat a b) (good h) (by rw [transpose]; exact good h.symm)
    (by
      rw [transpose, Bool.or_eq_true]
      by_contra! hn
      exact (deficit h hx hn.1).not_ge (deficit h.symm hy hn.2).le) i
  simpa [hit, mat, some_iff, every_iff, and_assoc, or_iff_not_imp_left] using hh

end Chart

def Touches (a b : Frame) (i : I) :=
  ∃ w : V, w ≠ 0 ∧ w ∈ Closed a ∧ w ∈ Closed b ∧ ⟪a i,w⟫ = 0

theorem Special.touches (h : Special a b) (i : I) : Touches a b i := by
  obtain ⟨j,hj,hk,hl⟩ := Chart.signs h i
  let d := ⟪b j,a i⟫
  have hn : -1 < d := by
    by_contra! hd
    have H : 0 ≤ ⟪b j + a i,b j + a i⟫ := real_inner_self_nonneg
    have hz : b j + a i = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      apply le_antisymm _ H
      rw [inner_add_left, inner_add_right, inner_add_right, a.inner_eq_ite,
        b.inner_eq_ite, if_pos rfl, if_pos rfl, real_inner_comm (b j) (a i)]
      unfold d at hd
      linarith
    obtain ⟨x,hx,hy⟩ := h.overlap
    have hi : ⟪b j + a i,x⟫ = 0 := by rw [hz, inner_zero_left]
    rw [inner_add_left] at hi
    exact (add_pos (hy j) (hx i)).ne' hi
  let w := b j - d • a i
  have hw : 0 < ⟪b j,w⟫ := by
    unfold w
    rw [inner_sub_right,
      real_inner_smul_right, b.inner_eq_ite, if_pos rfl]
    unfold d at *
    nlinarith
  have hi : ⟪a i,w⟫ = 0 := by
    unfold w d
    rw [inner_sub_right, real_inner_smul_right, a.inner_eq_ite, if_pos rfl,
      real_inner_comm (b j) (a i)]
    ring
  refine ⟨w,fun hz => by rw [hz,inner_zero_right] at hw; exact lt_irrefl _ hw, ?_, ?_, hi⟩
  · intro k
    by_cases e : k = i
    · subst k; exact hi.ge
    unfold w
    rw [inner_sub_right, real_inner_smul_right, a.inner_eq_ite, if_neg e, mul_zero, sub_zero,
      real_inner_comm]
    exact hk k e
  · intro k
    by_cases e : k = j
    · subst k; exact hw.le
    unfold w d
    rw [inner_sub_right, real_inner_smul_right, b.inner_eq_ite, if_neg e]
    rcases hl with hh|hh
    · rw [hh]; simp
    exact sub_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hj (hh k e))

end Seven
