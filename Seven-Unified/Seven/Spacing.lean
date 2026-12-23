import Seven.Bar

noncomputable section
open RealInnerProductSpace
namespace Seven
variable {a b : Frame} {p : V} {v : ℝ → V} {s t e f : ℝ} {z : Arc}

theorem Bar.gap (h : Bar p v a s e) (hd : Disjoint (Strict a) (Strict b))
    (m : ∀ r, t ≤ r → r ≤ t+1 → v r ∈ Closed b) : Crossing.Split s t := by
  have u := excluded (by linarith : s ≤ s+1) (by linarith : t ≤ t+1)
    (fun r l k d y => Set.disjoint_left.mp (mixed hd) (h.inside r l k) (m r d y))
  unfold Crossing.Split
  grind

theorem Bar.bounds (g : Compass p v) (h : Bar p v a 0 0) (hd : Disjoint (Strict a) (Strict b))
    (m : ∀ r, t ≤ r → r ≤ t+1 → v r ∈ Closed b) (lo : 0 ≤ t) (hi : t < 4) :
    1 ≤ t ∧ t ≤ 3 := by
  have u := h.gap hd m
  unfold Crossing.Split at u
  refine ⟨by grind,?_⟩
  by_contra! e
  have hx := h.inside (t+1-4) (by linarith) (by linarith)
  rw [← g.full (t+1-4),sub_add_cancel] at hx
  exact Set.disjoint_left.mp (mixed hd) hx (m _ (by linarith) le_rfl)

theorem Short.wrap (g : Compass p v) (h : Short p v a z) (lo : z.l = 0) (hi : z.r = 0) :
    Short p v a ⟨4,4,le_rfl,by norm_num⟩ := by
  obtain ⟨i,d,t,u,ht,hu,k⟩ := h.rep
  refine ⟨i,d,t,u,ht,hu,?_⟩
  have e : v 4 = v 0 := by simpa using g.full 0
  simp only [lo,hi] at k
  simpa only [e] using k

theorem short_out (g : Compass p v) (h : Bar p v a 0 0)
    (hd : Disjoint (Strict a) (Strict b)) (k : ∃ i : Equiv.Perm I, Polar.D (b.reindex i) p) :
    ∃ z : Arc, Crossing.Out z ∧ Short p v b z := by
  obtain ⟨y,lo,hi,hy⟩ := short_locate g k
  have f := hy.avoid g hd.symm h.mem
  have r := hy.leRight g hd.symm (by norm_num : (0:ℝ) ≤ 0+1) h.mem (by linarith)
  have j := y.ordered
  unfold Avoid at f
  rcases lt_or_ge 1 y.l with l|l
  · exact ⟨y,⟨l,by grind⟩,hy⟩
  have e := h.contact g hy hd lo (by linarith)
  have t : y.r = 0 := by grind
  exact ⟨_,⟨by norm_num,le_rfl⟩,Short.wrap g hy e.symm t⟩

end Seven
