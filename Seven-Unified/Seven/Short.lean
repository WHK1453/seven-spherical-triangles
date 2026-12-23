import Seven.Poles
noncomputable section
open RealInnerProductSpace
namespace Seven
variable {a b : Frame} {p x y : V} {v : ℝ → V} {s t : ℝ} {z : Arc}

structure Short (p : V) (v : ℝ → V) (a : Frame) (z : Arc) : Prop where
  rep : ∃ e : Equiv.Perm I, Polar.D (a.reindex e) p ∧ Rays v p (a.reindex e) z

theorem short_locate (g : Compass p v) (h : ∃ e : Equiv.Perm I, Polar.D (a.reindex e) p) :
    ∃ z : Arc, 0 ≤ z.l ∧ z.l < 4 ∧ Short p v a z := by
  obtain ⟨e,he⟩ := h
  obtain ⟨_,w,rfl⟩ := g.2
  obtain ⟨z,lo,hi,f⟩ := w.arc he
  exact ⟨z,lo,hi,⟨e,he,f⟩⟩

theorem unscale {r : ℝ} (hr : 0 < r) (e : x = r • y) (h : x ∈ Closed a) :
    y ∈ Closed a := by
  intro i
  have hh := h i
  rw [e,real_inner_smul_right] at hh
  exact nonneg_of_mul_nonneg_right hh hr

theorem Short.ends (h : Short p v a z) : v z.l ∈ Closed a ∧ v z.r ∈ Closed a := by
  obtain ⟨e,d,r,u,hr,hu,k⟩ := h.rep
  rw [← (permute a e).2.1]
  rcases k with ⟨f,g⟩|⟨f,g⟩
  · exact ⟨unscale hr f d.left.1,unscale hu g d.right.1⟩
  exact ⟨unscale hu g d.right.1,unscale hr f d.left.1⟩

theorem Short.cone (h : Short p v a z) (hx : x ∈ Closed a) (he : ⟪p,x⟫ = 0) :
    Cone2 (v z.l) (v z.r) x := by
  obtain ⟨e,d,r,u,hr,hu,k⟩ := h.rep
  rw [← (permute a e).2.1] at hx
  obtain ⟨c,f,hc,hf,g⟩ := d.trace_decomp hx he
  rcases k with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j,smul_smul,smul_smul] at g
  · exact ⟨_,_,mul_nonneg hc hr.le,mul_nonneg hf hu.le,g⟩
  exact ⟨_,_,mul_nonneg hf hu.le,mul_nonneg hc hr.le,g.trans (add_comm _ _)⟩

theorem Short.point (g : Compass p v) (h : Short p v a z) (e : z.l = z.r) :
    Vertex a (v z.l) := by
  obtain ⟨i,d,r,u,hr,hu,k⟩ := h.rep
  let b := a.reindex i
  rw [← (permute a i).2.2]
  rw [← e] at k
  have q : Polar.L b p = r • v z.l ∧ Polar.R b p = u • v z.l := k.elim id id
  refine ⟨2,unit_of_support (by rw [(permute a i).2.1];exact h.ends.1)
    (g.hor z.l).2 2 (fun j hj => ?_)⟩
  fin_cases j
  · have he : ⟪b 0,Polar.R b p⟫ = 0 := by
      simp [Polar.R,inner_sub_right,real_inner_smul_right,b.inner_eq_ite,show (0:I) ≠ 2 by decide]
    rw [q.2,real_inner_smul_right] at he
    exact (mul_eq_zero.mp he).resolve_left hu.ne'
  · have he : ⟪b 1,Polar.L b p⟫ = 0 := by
      simp [Polar.L,inner_sub_right,real_inner_smul_right,b.inner_eq_ite,show (1:I) ≠ 2 by decide]
    rw [q.1,real_inner_smul_right] at he
    exact (mul_eq_zero.mp he).resolve_left hr.ne'
  exact (hj rfl).elim

theorem Short.inside (g : Compass p v) (h : Short p v a z) (l : z.l < t) (r : t < z.r) :
    v t ∈ Strict a := by
  obtain ⟨i,d,m,n,hm,hn,k⟩ := h.rep
  have f : 0 < ⟪a.reindex i 2,p⟫ := by
    rcases d.h2.eq_or_lt with he|he
    · have u (s) (hs : v s ∈ Closed a) : v s = a.reindex i 2 := by
        rw [← (permute a i).2.1] at hs
        obtain ⟨hu,hk⟩ := g.hor s
        obtain ⟨hx,hg⟩ := d.degenerate he.symm hs hu.ge
          (norm_ne_zero_iff.mp (by rw [hk];norm_num))
        have hh := congrArg norm hg
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hx,(a.reindex i).norm_eq_one,hk,mul_one] at hh
        rwa [hh,one_smul,eq_comm] at hg
      have j := z.short
      have x := g.inj (by linarith : z.r-4 < z.l) (by linarith)
        ((u _ h.ends.1).trans (u _ h.ends.2).symm)
      linarith
    exact he
  obtain ⟨c,b,hc,hb,eq⟩ := g.combo l r z.short.le
  rw [← (permute a i).1,eq]
  rcases k with ⟨e,y⟩|⟨e,y⟩
  · have x := d.interior f (div_pos hc hm) (div_pos hb hn)
    rwa [e,y,smul_smul,smul_smul,div_mul_cancel₀ _ hm.ne',div_mul_cancel₀ _ hn.ne'] at x
  have x := d.interior f (div_pos hb hm) (div_pos hc hn)
  rwa [e,y,smul_smul,smul_smul,div_mul_cancel₀ _ hm.ne',div_mul_cancel₀ _ hn.ne',add_comm] at x

theorem Short.mem (g : Compass p v) (h : Short p v a z) (l : z.l ≤ t) (r : t ≤ z.r) :
    v t ∈ Closed a := by
  rcases l.eq_or_lt with e|e
  · rw [← e]; exact h.ends.1
  rcases r.eq_or_lt with f|f
  · rw [f]; exact h.ends.2
  exact strict_closed (h.inside g e f)

end Seven
