import Seven.Longitude
import Seven.Types

noncomputable section
open RealInnerProductSpace Real
namespace Seven
def Compass (p : V) (v : ℝ → V) : Prop := ‖p‖ = 1 ∧ ∃ (b : Frame) (w : Wedge b p), v = w.dir
variable {p x y : V} {v : ℝ → V}

theorem axes (u : ‖p‖ = 1) (ux : ‖x‖ = 1) (uy : ‖y‖ = 1)
    (hx : ⟪p,x⟫ = 0) (hy : ⟪p,y⟫ = 0) (h : ⟪x,y⟫ = 0) :
    Compass p (fun t => cos (t * (π/2)) • x + sin (t * (π/2)) • y) := by
  let f : I → V := ![p,x,y]
  have hp : ⟪x,p⟫ = 0 := (real_inner_comm p x).trans hx
  have hq : ⟪y,p⟫ = 0 := (real_inner_comm p y).trans hy
  have hz : ⟪y,x⟫ = 0 := (real_inner_comm x y).trans h
  have of' : Orthonormal ℝ f := by
    apply orthonormal_iff_ite.mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f, *,show (1:I) ≠ 2 by decide,
      show (2:I) ≠ 1 by decide,show (2:I) ≠ 0 by decide, show (0:I) ≠ 2 by decide]
  obtain ⟨b,hb⟩ := frame_of of'
  have eb (i) : f i ∈ Closed b := by rw [← hb]; exact vertex_closed b i
  suffices ∀ a c : V, ⟪a,c⟫ = ⟪p,a⟫*⟪p,c⟫ + ⟪x,a⟫*⟪x,c⟫ + ⟪y,a⟫*⟪y,c⟫ from
    ⟨u,b,⟨x,y,eb 1,eb 2,eb 0,this,hx,hy,h,by simp [ux],by simp [uy]⟩,rfl⟩
  intro a c
  rw [← b.sum_inner_mul_inner,Fin.sum_univ_three]
  simp only [real_inner_comm a,hb]
  rfl

namespace Compass

theorem unit (g : Compass p v) : ‖p‖ = 1 := g.1

theorem neg (g : Compass p v) : Compass (-p) v := by
  have h := g.unit
  obtain ⟨b,w,rfl⟩ := g.2
  exact axes (by simp [h]) (by rw [norm_eq_sqrt_real_inner,w.uu,sqrt_one])
    (by rw [norm_eq_sqrt_real_inner,w.vv,sqrt_one]) (by simp [inner_neg_left,w.pu])
    (by simp [inner_neg_left,w.pv]) w.uv

theorem hor (g : Compass p v) (t : ℝ) : ⟪p,v t⟫ = 0 ∧ ‖v t‖ = 1 := by
  obtain ⟨_,w,rfl⟩ := g.2; exact w.horizontal t
theorem full (g : Compass p v) (t : ℝ) : v (t+4) = v t := by
  obtain ⟨_,w,rfl⟩ := g.2; exact w.full t
theorem half (g : Compass p v) (t : ℝ) : v (t+2) = -v t := by
  obtain ⟨_,w,rfl⟩ := g.2; exact w.half t

theorem plus (g : Compass p v) {s t : ℝ} (lo : t-1 < s) (hi : s < t+1) : 0 < ⟪v s,v t⟫ := by
  obtain ⟨_,w,rfl⟩ := g.2
  rw [w.dot]
  apply cos_pos_of_mem_Ioo
  constructor
  · nlinarith [mul_lt_mul_of_pos_right lo pi_pos]
  · nlinarith [mul_lt_mul_of_pos_right hi pi_pos]

theorem minus (g : Compass p v) {s t : ℝ} (lo : t+1 < s) (hi : s < t+3) : ⟪v s,v t⟫ < 0 := by
  have e := g.plus (s := s) (t := t+2) (by linarith) (by linarith)
  rwa [g.half,inner_neg_right,neg_pos] at e

theorem inj (g : Compass p v) {s t : ℝ} (lo : t-4 < s) (hi : s < t+4) (e : v s = v t) : s=t := by
  have h := (g.hor t).2
  obtain ⟨_,w,rfl⟩ := g.2
  have k := w.dot s t
  rw [e,real_inner_self_eq_norm_sq,h,one_pow] at k
  have l := (cos_eq_one_iff_of_lt_of_lt
    (show -(2*π) < (s-t)*(π/2) by nlinarith [mul_lt_mul_of_pos_right lo pi_pos])
    (by nlinarith [mul_lt_mul_of_pos_right hi pi_pos])).mp k.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_right (by positivity))

end Compass
end Seven
