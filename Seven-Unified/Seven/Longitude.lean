import Seven.Arcs
import Seven.Meridian

noncomputable section
open RealInnerProductSpace Real
namespace Seven.Wedge

variable {a b : Frame} {p x : V} (w : Wedge b p)

def dir (t : ℝ) := cos (t * (π/2)) • w.u + sin (t * (π/2)) • w.v

theorem dot (s t : ℝ) : ⟪w.dir s,w.dir t⟫ = cos ((s-t) * (π/2)) := by
  have h : ⟪w.v,w.u⟫ = 0 := by rw [real_inner_comm,w.uv]
  simp only [dir,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,w.uu,w.vv,w.uv,h,sub_mul,cos_sub]
  ring

theorem horizontal (t : ℝ) : ⟪p,w.dir t⟫ = 0 ∧ ‖w.dir t‖ = 1 := by
  constructor
  · simp [dir,inner_add_right,real_inner_smul_right,w.pu,w.pv]
  · rw [norm_eq_sqrt_real_inner,w.dot]
    simp

theorem full (t : ℝ) : w.dir (t+4) = w.dir t := by
  unfold dir
  rw [show (t+4)*(π/2) = t*(π/2) + 2*π by ring, cos_add_two_pi, sin_add_two_pi]

theorem half (t : ℝ) : w.dir (t+2) = -w.dir t := by
  unfold dir
  rw [show (t+2)*(π/2) = t*(π/2) + π by ring, cos_add_pi, sin_add_pi]
  module

theorem near (s t : ℝ) (hl : s ≤ t + 1) (hr : t ≤ s + 1) : 0 ≤ ⟪w.dir s,w.dir t⟫ := by
  rw [w.dot]
  apply cos_nonneg_of_neg_pi_div_two_le_of_le
  · nlinarith [mul_nonneg (show 0 ≤ s-t+1 by linarith) pi_pos.le]
  · nlinarith [mul_nonneg (show 0 ≤ t-s+1 by linarith) pi_pos.le]

theorem short_or_wrap {s t : ℝ} (h : 0 < ⟪w.dir s,w.dir t⟫) : t < s+1 ∨ 3+s < t := by
  by_contra! hn
  rw [real_inner_comm,w.dot] at h
  apply h.not_ge
  apply cos_nonpos_of_pi_div_two_le_of_le
  · nlinarith [mul_nonneg (show 0 ≤ t-s-1 by linarith) pi_pos.le]
  · nlinarith [mul_nonneg (show 0 ≤ s+3-t by linarith) pi_pos.le]

theorem param (hu : ‖x‖ = 1) (he : ⟪p,x⟫ = 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 4 ∧ w.dir t = x := by
  let A := ⟪w.u,x⟫
  let B := ⟪w.v,x⟫
  have eq : A^2+B^2=1 := by
    have h := w.dec x x
    rw [real_inner_self_eq_norm_sq,hu,he] at h
    unfold A B
    nlinarith
  have ex : A • w.u + B • w.v = x := by
    apply ext_inner_right ℝ
    intro y
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,w.dec x y,he,zero_mul,zero_add]
  let t := arccos A / (π/2)
  have hp : 0 < π/2 := by positivity
  have ht : 0 ≤ t := div_nonneg (arccos_nonneg _) hp.le
  have ht' : t ≤ 2 := (div_le_iff₀ hp).mpr (by linarith [arccos_le_pi A])
  have hs : sin (t*(π/2)) = |B| := by
    rw [show t*(π/2) = arccos A from div_mul_cancel₀ _ hp.ne',
      sin_arccos,show 1 - A^2 = B^2 by linarith,sqrt_sq_eq_abs]
  have hc : cos (t*(π/2)) = A := by
    rw [show t*(π/2) = arccos A from div_mul_cancel₀ _ hp.ne']
    exact cos_arccos (by nlinarith [sq_nonneg B]) (by nlinarith [sq_nonneg B])
  rcases le_or_gt 0 B with hb|hb
  · exact ⟨t,ht,by linarith,by rw [dir,hs,hc,abs_of_nonneg hb,ex]⟩
  have ht0 : 0 < t := lt_of_le_of_ne ht (by
    intro et
    rw [← et,zero_mul,sin_zero,abs_of_neg hb] at hs
    linarith)
  refine ⟨-t+4,by linarith,by linarith,?_⟩
  rw [w.full,dir,neg_mul,cos_neg,sin_neg,hc,hs,abs_of_neg hb,neg_neg,ex]

theorem ray (hn : x ≠ 0) (he : ⟪p,x⟫ = 0) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 4 ∧ x = ‖x‖ • w.dir s := by
  have hp := norm_pos_iff.mpr hn
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  obtain ⟨s,hs,ht,h⟩ := w.param hu (by rw [real_inner_smul_right,he,mul_zero])
  exact ⟨s,hs,ht,by rw [h,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]⟩

theorem arc (d : Polar.D a p) :
    ∃ z : Arc, 0 ≤ z.l ∧ z.l < 4 ∧ Rays w.dir p a z := by
  have hl : Polar.L a p ≠ 0 := by
    intro h
    have hh := d.width
    simp [h] at hh
  have hr : Polar.R a p ≠ 0 := by
    intro h
    have hh := d.width
    simp [h] at hh
  obtain ⟨s,s0,s4,hs⟩ := w.ray hl d.left.2.1
  obtain ⟨t,t0,t4,ht⟩ := w.ray hr d.right.2.1
  have u := norm_pos_iff.mpr hl
  have v := norm_pos_iff.mpr hr
  have f : 0 < ⟪w.dir s,w.dir t⟫ := by
    have h := d.width
    rw [hs,ht,real_inner_smul_left,real_inner_smul_right] at h
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h u.le) v.le
  rcases le_total s t with st|st
  · rcases w.short_or_wrap f with h|h
    · exact ⟨⟨s,t,st,h⟩,s0,s4,_,_,u,v,.inl ⟨hs,ht⟩⟩
    · exact ⟨⟨t,s+4,by linarith,by linarith⟩,t0,t4,_,_,u,v,.inr
        ⟨by change Polar.L a p = ‖Polar.L a p‖ • w.dir (s+4); rw [w.full]; exact hs,ht⟩⟩
  · rw [real_inner_comm] at f
    rcases w.short_or_wrap f with h|h
    · exact ⟨⟨t,s,st,h⟩,t0,t4,_,_,u,v,.inr ⟨hs,ht⟩⟩
    · exact ⟨⟨s,t+4,by linarith,by linarith⟩,s0,s4,_,_,u,v,.inl
        ⟨hs,by change Polar.R a p = ‖Polar.R a p‖ • w.dir (t+4); rw [w.full]; exact ht⟩⟩

theorem family {n : ℕ} (hu : ‖p‖ = 1) (o : ℕ → Frame)
    (hd : ∀ i, i < n → Polar.D (o i) p)
    (ha : ∀ i j, i < n → j < n → i ≠ j → Disjoint (Strict (o i)) (Strict (o j))) :
    ∃ f : Family n, f.p = p ∧ f.dir = w.dir ∧ f.oct = o ∧
      ∀ i, i < n → 0 ≤ (f.tr i).l ∧ (f.tr i).l < 4 := by
  have h (i : ℕ) : ∃ z : Arc, i < n → 0 ≤ z.l ∧ z.l < 4 ∧ Rays w.dir p (o i) z := by
    by_cases hi : i < n
    · obtain ⟨z,hz⟩ := w.arc (hd i hi)
      exact ⟨z,fun _ => hz⟩
    · exact ⟨⟨0,0,le_rfl,by norm_num⟩,fun h => (hi h).elim⟩
  choose tr ht using h
  exact ⟨⟨p,hu,w.dir,w.near,o,hd,ha,tr,fun i hi => (ht i hi).2.2⟩,rfl,rfl,rfl,
    fun i hi => ⟨(ht i hi).1,(ht i hi).2.1⟩⟩

theorem separation {n : ℕ} (hu : ‖p‖ = 1) (o : ℕ → Frame)
    (hd : ∀ i, i < n → Polar.D (o i) p)
    (ha : ∀ i j, i < n → j < n → i ≠ j → Disjoint (Strict (o i)) (Strict (o j))) :
    ∃ z : ℕ → Arc, (∀ i, i < n → 0 ≤ (z i).l ∧ (z i).l < 4 ∧ Rays w.dir p (o i) (z i)) ∧
    ∀ i j, i < n → j < n → i ≠ j →
      1 < max |(z i).l - (z j).l| |(z i).r - (z j).r| := by
  obtain ⟨f,hp,hv,ho,hk⟩ := w.family hu o hd ha
  refine ⟨f.tr,fun i hi => ⟨(hk i hi).1,(hk i hi).2,?_⟩,strict_lift f⟩
  rw [← hv,← hp,← ho]
  exact f.rays i hi

end Seven.Wedge
