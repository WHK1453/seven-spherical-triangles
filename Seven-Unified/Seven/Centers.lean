import Seven.Cut
noncomputable section
open RealInnerProductSpace
namespace Seven.Trim

theorem vanish {x y r s p q a b c : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p) (hq : 0 < q)
    (f : x*a+y*b ≤ 0) (g : r*a+s*c ≤ 0) (h : p*b+q*c ≤ 0)
    (t : 0 ≤ x*a+y*b+(r*a+s*c)+(p*b+q*c)) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have fa : a = 0 := by
    rcases lt_trichotomy a 0 with e|e|e
    · have hb : 0 < b := pos_of_mul_pos_right (by linarith [mul_neg_of_pos_of_neg hx e] : 0 < y*b) hy.le
      have hc : 0 < c := pos_of_mul_pos_right (by linarith [mul_neg_of_pos_of_neg hr e] : 0 < s*c) hs.le
      linarith [mul_pos hp hb,mul_pos hq hc]
    · exact e
    · have hb : b < 0 := neg_of_mul_neg_right (by linarith [mul_pos hx e] : y*b < 0) hy.le
      have hc : c < 0 := neg_of_mul_neg_right (by linarith [mul_pos hr e] : s*c < 0) hs.le
      linarith [mul_neg_of_pos_of_neg hp hb,mul_neg_of_pos_of_neg hq hc]
  rw [fa,mul_zero,zero_add] at f g
  rw [fa,mul_zero,mul_zero,zero_add,zero_add] at t
  exact ⟨fa,(mul_eq_zero.mp (show y*b=0 by linarith)).resolve_left hy.ne',
    (mul_eq_zero.mp (show s*c=0 by linarith)).resolve_left hs.ne'⟩

theorem centers (a : Frame) (s : I → Frame) (w : I → V)
    (hd : ∀ ⦃i j⦄, i ≠ j → Disjoint (Strict (s i)) (Strict (s j)))
    (hw : ∀ i, Slice a (s i) (w i)) :
    ∃ z ∈ Strict a, ∀ i, ⟪w i,z⟫ < 0 := by
  obtain ⟨x,y,hx,hy,h⟩ := survive a s w hd hw 0 1 (by decide)
  obtain ⟨r,t,hr,ht,g⟩ := survive a s w hd hw 0 2 (by decide)
  obtain ⟨p,q,hp,hq,f⟩ := survive a s w hd hw 1 2 (by decide)
  refine ⟨x • a 0 + y • a 1 + (r • a 0 + t • a 2) + (p • a 1 + q • a 2),?_,?_⟩
  · intro i
    fin_cases i <;> simp [inner_add_right,real_inner_smul_right,a.inner_eq_ite,
      show (2:I) ≠ 1 by decide,show (2:I) ≠ 0 by decide,
      show (1:I) ≠ 2 by decide,show (0:I) ≠ 2 by decide] <;> linarith
  · intro i
    simp only [inner_add_right,real_inner_smul_right]
    by_contra! e
    obtain ⟨i0,i1,i2⟩ := vanish hx hy hr ht hp hq (h i) (g i) (f i) e
    have z := (a.sum_repr' (w i)).symm
    rw [Fin.sum_univ_three,real_inner_comm (w i),real_inner_comm (w i) (a 1),
      real_inner_comm (w i) (a 2),i0,i1,i2] at z
    exact (hw i).ne (by simpa using z)

end Seven.Trim
