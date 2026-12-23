import Seven.Centers
import Seven.Choose
import Seven.Nonplanar
noncomputable section
open RealInnerProductSpace
namespace Seven.Trim
open Parity
variable {a b : Frame} {r s x y w : V}

structure Divides (r x s y : V) : Prop where
  ux : ‖x‖ = 1
  uy : ‖y‖ = 1
  ne : x ≠ y
  sep : ∃ w : V, 0 < ⟪w,r⟫ ∧ 0 ≤ ⟪w,x⟫ ∧ ⟪w,s⟫ < 0 ∧ ⟪w,y⟫ ≤ 0

theorem Divides.symm (h : Divides r x s y) : Divides s y r x := by
  obtain ⟨a,b,c,w,d,e,f,g⟩ := h
  exact ⟨b,a,c.symm,-w,by simp [inner_neg_left,f],by simp [inner_neg_left,g],
    by simp [inner_neg_left,d],by simp [inner_neg_left,e]⟩

theorem Divides.eq (h : Divides r x s y) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : a+b+c+d = 1)
    (he : a • r + b • x = c • s + d • y) : False := by
  obtain ⟨u,v,n,w,wr,wx,ws,wy⟩ := h
  have e := congrArg (fun z => ⟪w,z⟫) he
  simp only [inner_add_right,real_inner_smul_right] at e
  have h1 := mul_nonneg ha wr.le
  have h2 := mul_nonneg hb wx
  have h3 := mul_nonpos_of_nonneg_of_nonpos hc ws.le
  have h4 := mul_nonpos_of_nonneg_of_nonpos hd wy
  have ea := (mul_eq_zero.mp (show a*⟪w,r⟫ = 0 by linarith)).resolve_right wr.ne'
  have ec := (mul_eq_zero.mp (show c*⟪w,s⟫ = 0 by linarith)).resolve_right ws.ne
  rw [ea,ec,zero_smul,zero_smul,zero_add,zero_add] at he
  have bd := congrArg norm he
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb,abs_of_nonneg hd,u,v,mul_one] at bd
  rw [← bd] at he
  have m := congrArg (fun z : V => b⁻¹ • z) he
  change b⁻¹ • (b • x) = b⁻¹ • (b • y) at m
  rw [smul_smul,smul_smul,inv_mul_cancel₀ (by linarith : b ≠ 0),one_smul,one_smul] at m
  exact n m

theorem Divides.rr (h : Divides r x s y) : Safe r x s y :=
  fun t ht => h.eq (t 0).property.1 (t 1).property.1 (t 2).property.1 (t 3).property.1 ht

theorem Divides.rb (h : Divides r x s y) : Safe r x y s := by
  intro t ht e
  rw [add_comm ((t 2).val • y)] at e
  exact h.eq (t 0).property.1 (t 1).property.1 (t 3).property.1 (t 2).property.1 (by linarith) e

theorem Divides.br (h : Divides r x s y) : Safe x r s y := by
  intro t ht e
  rw [add_comm ((t 0).val • x)] at e
  exact h.eq (t 1).property.1 (t 0).property.1 (t 2).property.1 (t 3).property.1 (by linarith) e

theorem Divides.bb (h : Divides r x s y) : Safe x r y s := by
  intro t ht e
  rw [add_comm ((t 0).val • x),add_comm ((t 2).val • y)] at e
  exact h.eq (t 1).property.1 (t 0).property.1 (t 3).property.1 (t 2).property.1 (by linarith) e

theorem same (h : Disjoint (Strict a) (Strict b)) (hr : r ∈ Strict a) (hs : s ∈ Strict b)
    (hx : x ∈ Closed a) (hy : y ∈ Closed b) (ux : ‖x‖ = 1) (uy : ‖y‖ = 1)
    (hn : x ≠ y) : Divides r x s y := by
  obtain ⟨w,hw,wa,wb⟩ := antipodal h
  have f := veryAcute hr wa hw
  have g := veryAcute hs wb (neg_ne_zero.mpr hw)
  have k := acute wb hy
  rw [real_inner_comm] at f
  rw [real_inner_comm,inner_neg_left,neg_pos] at g
  rw [inner_neg_left,neg_nonneg] at k
  exact ⟨ux,uy,hn,w,f,acute wa hx,g,k⟩

end Seven.Trim
