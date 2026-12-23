import Seven.Short
noncomputable section
open RealInnerProductSpace
namespace Seven
variable {a b : Frame} {p x : V} {v : ℝ → V} {s t l r u d : ℝ} {z : Arc}

theorem Short.opposite (g : Compass p v) (h : Short p v a z)
    (k : Pole (-p) v b s) (hd : Disjoint (Strict a) (Strict b)) :
    ∃ x, x ≠ 0 ∧ Cone2 (v z.l) (v z.r) x ∧ Cone2 (v (s+2)) (v (s+3)) x := by
  obtain ⟨i,e,_⟩ := h.rep
  rw [← (permute a i).1] at hd
  obtain ⟨y,hn,he,ha,hb⟩ := e.polar_opposite g.unit k.pole hd
  rw [(permute a i).2.1] at ha
  obtain ⟨t,u,ht,hu,eq⟩ := k.cone _ hb (by rw [inner_neg_left,inner_neg_right,he,neg_zero,neg_zero])
  refine ⟨y,hn,h.cone ha he,t,u,ht,hu,?_⟩
  rw [g.half,show s+3=s+1+2 by ring,g.half,smul_neg,smul_neg,← neg_add,← eq,neg_neg]

theorem shiftCone (g : Compass p v) (e : Cone2 (v s) (v t) x) :
    Cone2 (v (s+4)) (v (t+4)) x := by rwa [g.full,g.full]

theorem Short.reach (g : Compass p v) (h : Short p v a z)
    (k : Pole (-p) v b s) (hd : Disjoint (Strict a) (Strict b))
    (hl : 0 ≤ z.l) (hr : z.l < 4) (hs : 0 ≤ s) (ht : s < 4) :
    Uncut.Reaches s z := by
  obtain ⟨x,hn,hx,hy⟩ := h.opposite g k hd
  have hz := z.short
  have ho := z.ordered
  have h0 : Cone2 (v (s-2)) (v (s-1)) x := by
    rw [← g.full (s-2),← g.full (s-1),show s-2+4=s+2 by ring,show s-1+4=s+3 by ring]
    exact hy
  unfold Uncut.Reaches
  by_contra! f
  rcases lt_or_ge z.r (s-2) with e|e
  · exact g.between ho hz.le (by linarith) (by linarith) e (by linarith) hx h0 hn
  have u : s-1 < z.l := by grind
  rcases lt_or_ge z.r (s+2) with m|m
  · exact g.between ho hz.le (by linarith) (by linarith) m (by linarith) hx hy hn
  have t : s+3 < z.l := by grind
  exact g.between (by linarith) (by linarith) ho hz.le t (by linarith) hy hx hn

theorem Short.hit (g : Compass p v) (h : Short p v a z)
    (k : Pole (-p) v b s) (hd : Disjoint (Strict a) (Strict b)) :
    MeetsOpposite s z := by
  obtain ⟨x,hn,hx,hy⟩ := h.opposite g k hd
  by_contra! f
  unfold MeetsOpposite at f
  push Not at f
  exact g.between z.ordered z.short.le (by linarith) (by linarith) f.2 (by linarith) hx hy hn

theorem excluded (h : l ≤ r) (k : u ≤ d)
    (e : ∀ t : ℝ, l < t → t < r → u ≤ t → t ≤ d → False) :
    l = r ∨ r ≤ u ∨ d ≤ l := by
  by_contra! hn
  apply e (max u (min d ((l+r)/2))) <;> grind

theorem Short.outside (g : Compass p v) (h : Short p v a z)
    (hd : Disjoint (Strict a) (Strict b)) (k : u ≤ d)
    (m : ∀ t, u ≤ t → t ≤ d → v t ∈ Closed b) : z.l = z.r ∨ z.r ≤ u ∨ d ≤ z.l :=
  excluded z.ordered k (fun t l r f i => Set.disjoint_left.mp (mixed hd)
    (h.inside g l r) (m t f i))

theorem Short.avoid (g : Compass p v) (h : Short p v a z)
    (hd : Disjoint (Strict a) (Strict b))
    (m : ∀ t, s ≤ t → t ≤ s+1 → v t ∈ Closed b) : Avoid s z := by
  have k := h.outside g hd (by linarith : s ≤ s+1) m
  exact k.imp_right Or.symm

theorem Short.leRight (g : Compass p v) (h : Short p v a z)
    (hd : Disjoint (Strict a) (Strict b)) (k : u ≤ d)
    (m : ∀ t, u ≤ t → t ≤ d → v t ∈ Closed b) (l : z.l < d+4) :
    z.l = z.r ∨ z.r ≤ u+4 := by
  have t := h.outside g hd (show u+4 ≤ d+4 by linarith)
    (fun t ht ht' => by
      rw [show t = t-4+4 by ring,g.full]
      exact m _ (by linarith) (by linarith))
  grind

end Seven
