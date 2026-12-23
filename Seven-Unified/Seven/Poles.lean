import Seven.Direction
noncomputable section
open RealInnerProductSpace Real
namespace Seven
variable {a b : Frame} {p x y : V} {v : ℝ → V} {s t : ℝ}

structure Pole (p : V) (v : ℝ → V) (a : Frame) (s : ℝ) : Prop where
  pole : Vertex a p
  starts : Vertex a (v s)
  ends : Vertex a (v (s+1))
  mem : ∀ t, s ≤ t → t ≤ s+1 → v t ∈ Closed a
  edge : ∀ t, s < t → t < s+1 → ∃ i, a i = p ∧ EdgeAt a (v t) i
  cone : ∀ x ∈ Closed a, ⟪p,x⟫ = 0 → Cone2 (v s) (v (s+1)) x

theorem sector_mem (g : Compass p v) (hx : v s ∈ Closed a) (hy : v (s+1) ∈ Closed a)
    (l : s ≤ t) (r : t ≤ s+1) : v t ∈ Closed a := by
  rcases l.eq_or_lt with e|e
  · rwa [← e]
  rcases r.eq_or_lt with h|h
  · rwa [h]
  obtain ⟨m,n,hm,hn,z⟩ := g.combo e h le_rfl
  intro i
  rw [z,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  exact add_nonneg (mul_nonneg hm.le (hx i)) (mul_nonneg hn.le (hy i))

theorem pole_mk (g : Compass p v) (e : Equiv.Perm I) (h : a.reindex e 0 = p)
    (k : Ends v s (a.reindex e 1) (a.reindex e 2)) : Pole p v a s := by
  let b := a.reindex e
  have c := (permute a e).2.1
  have u : Vertex a (v s) ∧ Vertex a (v (s+1)) := by
    rw [← (permute a e).2.2,← (permute a e).2.2]
    rcases k with ⟨f,t⟩|⟨f,t⟩
    · exact ⟨⟨1,f.symm⟩,⟨2,t.symm⟩⟩
    · exact ⟨⟨2,f.symm⟩,⟨1,t.symm⟩⟩
  have mem {z} (hz : Vertex a z) : z ∈ Closed a := by
    obtain ⟨i,rfl⟩ := hz; exact vertex_closed a i
  refine ⟨((permute a e).2.2 _).mp ⟨0,h⟩,u.1,u.2,
    fun _ => sector_mem g (mem u.1) (mem u.2),?_,?_⟩
  · intro t hl hr
    obtain ⟨m,n,hm,hn,z⟩ := g.combo hl hr le_rfl
    have y : ∃ m n : ℝ, 0 < m ∧ 0 < n ∧ v t = m • b 1 + n • b 2 := by
      rcases k with ⟨f,r⟩|⟨f,r⟩ <;> rw [f,r] at z
      · exact ⟨m,n,hm,hn,z⟩
      exact ⟨n,m,hn,hm,z.trans (add_comm _ _)⟩
    obtain ⟨m,n,hm,hn,z⟩ := y
    have hp : a (e.symm 0) = p := by simpa only [OrthonormalBasis.reindex_apply] using h
    refine ⟨e.symm 0,hp,by rw [hp]; exact (g.hor t).1,?_⟩
    intro j hj
    obtain ⟨l,rfl⟩ := e.symm.surjective j
    rw [← OrthonormalBasis.reindex_apply,z,inner_add_right,
      real_inner_smul_right,real_inner_smul_right]
    change 0 < m * ⟪b l,b 1⟫ + n * ⟪b l,b 2⟫
    rw [b.inner_eq_ite,b.inner_eq_ite]
    fin_cases l
    · exact (hj rfl).elim
    · simpa [show (1:I) ≠ 2 by decide] using hm
    · simpa [show (2:I) ≠ 1 by decide] using hn
  · intro x hx he
    have h0 : ⟪b 0,x⟫ = 0 := by change ⟪a.reindex e 0,x⟫ = 0; rwa [h]
    have z := (b.sum_repr' x).symm
    rw [Fin.sum_univ_three,h0,zero_smul,zero_add] at z
    rw [← c] at hx
    have t : Cone2 (b 1) (b 2) x := ⟨_,_,hx 1,hx 2,z⟩
    rcases k with ⟨f,r⟩|⟨f,r⟩ <;> rw [f,r]
    · exact t
    exact t.flip

theorem pole_aux (hp : Vertex a p) :
    ∃ e : Equiv.Perm I, a.reindex e 0 = p := by
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨e,h,_⟩ := first_two a hj.symm
  exact ⟨e,h⟩

theorem pole_locate (g : Compass p v) (hp : Vertex a p) :
    ∃ s, 0 ≤ s ∧ s < 4 ∧ Pole p v a s := by
  obtain ⟨e,h⟩ := pole_aux hp
  let b := a.reindex e
  obtain ⟨s,lo,hi,hs⟩ := g.orient (b.norm_eq_one 1) (b.norm_eq_one 2)
    (by rw [← h];exact (b.inner_eq_ite 0 1).trans (if_neg (by decide)))
    (by rw [← h];exact (b.inner_eq_ite 0 2).trans (if_neg (by decide)))
    ((b.inner_eq_ite 1 2).trans (if_neg (by decide)))
  exact ⟨s,lo,hi,pole_mk g e h hs⟩

theorem pole_anchor (hp : Vertex a p) : ∃ v, Compass p v ∧ Pole p v a 3 := by
  obtain ⟨e,h⟩ := pole_aux hp
  let b := a.reindex e
  let v := fun t : ℝ => cos (t*(π/2)) • b 2 + sin (t*(π/2)) • (-b 1)
  have g : Compass p v := axes (pole_unit hp) (b.norm_eq_one 2) (by simp [b.norm_eq_one])
    (by rw [← h];exact (b.inner_eq_ite 0 2).trans (if_neg (by decide)))
    (by rw [inner_neg_right,neg_eq_zero,← h];exact (b.inner_eq_ite 0 1).trans (if_neg (by decide)))
    (by rw [inner_neg_right,neg_eq_zero];exact (b.inner_eq_ite 2 1).trans (if_neg (by decide)))
  have u : v 0 = b 2 := by simp [v]
  have r : v 1 = -b 1 := by simp [v]
  refine ⟨v,g,pole_mk g e h (.inl ⟨?_,?_⟩)⟩
  · rw [show (3:ℝ)=1+2 by norm_num,g.half,r,neg_neg]
  · rw [show (3:ℝ)+1=0+4 by norm_num,g.full,u]

end Seven
