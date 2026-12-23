import Seven.Bands

noncomputable section
open RealInnerProductSpace Real
namespace Seven
variable {a b : Frame} {p x : V} {v : ℝ → V} {s t e f : ℝ} {z : Arc}

structure Bar (p : V) (v : ℝ → V) (a : Frame) (s e : ℝ) : Prop where
  rep : ∃ i : Equiv.Perm I, Polar.C (a.reindex i) p ∧ a.reindex i 2 = v e
  at_end : e = s ∨ e = s+1
  mem : ∀ t, s ≤ t → t ≤ s+1 → v t ∈ Closed a
  inside : ∀ t, s < t → t < s+1 → v t ∈ Strict a

theorem bar_mk (g : Compass p v) (i : Equiv.Perm I) (c : Polar.C (a.reindex i) p)
    (ends : Ends v s (a.reindex i 2) (Polar.M (a.reindex i) p))
    (u : e = s ∨ e = s+1) (he : a.reindex i 2 = v e) : Bar p v a s e := by
  obtain ⟨_,_,_,h⟩ := c.ortho g.unit
  have he' := vertex_closed (a.reindex i) 2
  refine ⟨⟨i,c,he⟩,u,?_,?_⟩
  · intro t l r
    rw [← (permute a i).2.1]
    apply sector_mem g _ _ l r
    all_goals rcases ends with ⟨y,k⟩|⟨y,k⟩ <;> first | rwa [y] | rwa [k]
  · intro t l r
    obtain ⟨m,n,hm,hn,w⟩ := g.combo l r le_rfl
    rw [← (permute a i).1,w]
    rcases ends with ⟨y,k⟩|⟨y,k⟩ <;> rw [y,k]
    · rw [add_comm]; exact c.interior hn hm
    exact c.interior hm hn

theorem bar_locate (g : Compass p v) (h : ∃ i : Equiv.Perm I, Polar.C (a.reindex i) p) :
    ∃ s e, 0 ≤ s ∧ s < 4 ∧ Bar p v a s e := by
  obtain ⟨i,c⟩ := h
  obtain ⟨hm,hz,hu,_⟩ := c.ortho g.unit
  obtain ⟨s,lo,hi,k⟩ := g.orient ((a.reindex i).norm_eq_one 2) hu
    ((real_inner_comm _ _).trans c.h2) hm hz
  rcases k with y|y
  · exact ⟨s,s,lo,hi,bar_mk g i c (.inl y) (.inl rfl) y.1.symm⟩
  exact ⟨s,s+1,lo,hi,bar_mk g i c (.inr y) (.inr rfl) y.2.symm⟩

theorem bar_anchor (hu : ‖p‖ = 1) (h : ∃ i : Equiv.Perm I, Polar.C (a.reindex i) p) :
    ∃ v, Compass p v ∧ Bar p v a 0 0 := by
  obtain ⟨i,c⟩ := h
  obtain ⟨hm,hz,hk,_⟩ := c.ortho hu
  let b := a.reindex i
  let v := fun t : ℝ => cos (t*(π/2)) • b 2 + sin (t*(π/2)) • Polar.M b p
  have g : Compass p v := axes hu (b.norm_eq_one 2) hk ((real_inner_comm _ _).trans c.h2) hm hz
  have u : v 0 = b 2 := by simp [v]
  have r : v (0+1) = Polar.M b p := by simp [v]
  exact ⟨v,g,bar_mk g i c (.inl ⟨u,r⟩) (.inl rfl) u.symm⟩

theorem Bar.vert (h : Bar p v a s e) : Vertex a (v e) := by
  obtain ⟨i,_,k⟩ := h.rep
  exact ((permute a i).2.2 _).mp ⟨2,k⟩

theorem Bar.neg (h : Bar p v a s e) : Bar (-p) v a s e := by
  obtain ⟨i,c,k⟩ := h.rep
  let j := i.trans (Equiv.swap 0 1)
  have x : a.reindex j 0 = a.reindex i 1 := by simp [j,OrthonormalBasis.reindex_apply]
  have y : a.reindex j 1 = a.reindex i 0 := by simp [j,OrthonormalBasis.reindex_apply]
  have z : a.reindex j 2 = a.reindex i 2 := by
    simp [j,OrthonormalBasis.reindex_apply,Equiv.swap_apply_of_ne_of_ne
      (show (2:I) ≠ 0 by decide) (show (2:I) ≠ 1 by decide)]
  refine ⟨⟨j,⟨?_,?_,?_⟩,z.trans k⟩,h.at_end,h.mem,h.inside⟩
  · rw [x,inner_neg_right,neg_lt_zero]; exact c.h1
  · rw [y,inner_neg_right,neg_pos]; exact c.h0
  · rw [z,inner_neg_right,c.h2,neg_zero]

theorem Bar.contact (g : Compass p v) (h : Bar p v a s e) (k : Short p v b z)
    (hd : Disjoint (Strict a) (Strict b)) (l : s ≤ z.l) (r : z.l ≤ s+1) :
    e = z.l := by
  obtain ⟨i,c,y⟩ := h.rep
  obtain ⟨j,d,_⟩ := k.rep
  have m := k.ends.1
  have n := h.mem _ l r
  rw [← (permute b j).2.1] at m
  rw [← (permute a i).2.1] at n
  rw [← (permute b j).1,← (permute a i).1] at hd
  have z' := h.at_end
  exact g.inj (by grind) (by grind)
    (y.symm.trans (c.contact d hd.symm (g.hor _).2 m n (g.hor _).1))

end Seven
