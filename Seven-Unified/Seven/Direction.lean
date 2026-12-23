import Seven.Compass
noncomputable section
open RealInnerProductSpace Real
namespace Seven
variable {p x y : V} {v : ℝ → V} {s t l r : ℝ}

def Ends (v : ℝ → V) (s : ℝ) (x y : V) :=
  (v s = x ∧ v (s+1) = y) ∨ (v s = y ∧ v (s+1) = x)

theorem Compass.orient (g : Compass p v) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (px : ⟪p,x⟫ = 0) (py : ⟪p,y⟫ = 0) (xy : ⟪x,y⟫ = 0) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 4 ∧ Ends v s x y := by
  obtain ⟨_,w,rfl⟩ := g.2
  obtain ⟨a,ha,ka,rfl⟩ := w.param hx px
  obtain ⟨b,hb,kb,rfl⟩ := w.param hy py
  have h1 : ¬(b-1 < a ∧ a < b+1) := fun h => (g.plus h.1 h.2).ne' xy
  have h2 : ¬(b+1 < a ∧ a < b+3) := fun h => (g.minus h.1 h.2).ne xy
  have h3 : ¬(a+1 < b ∧ b < a+3) := fun h => (g.minus h.1 h.2).ne
    ((real_inner_comm _ _).trans xy)
  have h4 : ¬(b+3 < a) := fun h => (g.plus (t := b+4) (s := a) (by linarith)
    (by linarith)).ne' (by rw [w.full]; exact xy)
  have h5 : ¬(a+3 < b) := fun h => (g.plus (t := a+4) (s := b) (by linarith)
    (by linarith)).ne' (by rw [w.full,real_inner_comm]; exact xy)
  have e : a+1 = b ∨ b+1 = a ∨ a+1 = b+4 ∨ b+1 = a+4 := by grind
  rcases e with e|e|e|e
  · exact ⟨a,ha,ka,.inl ⟨rfl,congrArg w.dir e⟩⟩
  · exact ⟨b,hb,kb,.inr ⟨rfl,congrArg w.dir e⟩⟩
  · exact ⟨a,ha,ka,.inl ⟨rfl,by rw [e,w.full]⟩⟩
  · exact ⟨b,hb,kb,.inr ⟨rfl,by rw [e,w.full]⟩⟩

theorem Compass.combo (g : Compass p v) (hl : l < t) (hr : t < r) (h : r ≤ l+1) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ v t = a • v l + b • v r := by
  have pos (i j : ℝ) (e : i < j) (f : j ≤ i+1) : 0 < sin ((j-i)*(π/2)) := by
    apply sin_pos_of_pos_of_lt_pi
    · exact mul_pos (by linarith) (by positivity)
    · nlinarith [mul_le_mul_of_nonneg_right f pi_pos.le,pi_pos]
  have e := pos l r (by linarith) h
  let a := sin ((r-t)*(π/2))
  let b := sin ((t-l)*(π/2))
  let d := sin ((r-l)*(π/2))
  refine ⟨a/d,b/d,div_pos (pos _ _ hr (by linarith)) e,div_pos (pos _ _ hl (by linarith)) e,?_⟩
  have hd : d ≠ 0 := e.ne'
  obtain ⟨_,w,rfl⟩ := g.2
  apply ext_inner_right ℝ
  intro z
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  field_simp
  simp only [d,a,b,Wedge.dir,inner_add_left,real_inner_smul_left,sub_mul,sin_sub]
  ring

def Cone2 (x y z : V) := ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • x + b • y

theorem Cone2.flip {z : V} (h : Cone2 x y z) : Cone2 y x z := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  exact ⟨b,a,hb,ha,e.trans (add_comm _ _)⟩

theorem Cone2.pos {z m : V} (h : Cone2 x y z) (hn : z ≠ 0) (hx : 0 < ⟪x,m⟫)
    (hy : 0 < ⟪y,m⟫) : 0 < ⟪z,m⟫ := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rcases ha.eq_or_lt with e|e
  · rw [← e,zero_mul,zero_add]
    exact mul_pos (lt_of_le_of_ne hb (by intro f;simp [← e,← f] at hn)) hy
  exact add_pos_of_pos_of_nonneg (mul_pos e hx) (mul_nonneg hb hy.le)

theorem Compass.between (g : Compass p v) (a : l ≤ r) (b : r ≤ l+1) (c : s ≤ t)
    (d : t ≤ s+1) (f : r < s) (k : t < l+4) (hx : Cone2 (v l) (v r) x)
    (hy : Cone2 (v s) (v t) x) (hn : x ≠ 0) : False := by
  obtain ⟨m,hm,hm'⟩ := exists_between (show max r (t-2) < min s (l+2) by
    simp only [max_lt_iff,lt_min_iff]; constructor <;> constructor <;> linarith)
  rw [max_lt_iff] at hm
  rw [lt_min_iff] at hm'
  have p1 : 0 < ⟪x,v (m-1)⟫ := hx.pos hn (g.plus (by linarith) (by linarith))
    (g.plus (by linarith) (by linarith))
  have p2 : 0 < ⟪x,v (m+1)⟫ := hy.pos hn (g.plus (by linarith) (by linarith))
    (g.plus (by linarith) (by linarith))
  rw [show m+1=m-1+2 by ring,g.half,inner_neg_right] at p2
  linarith

end Seven
