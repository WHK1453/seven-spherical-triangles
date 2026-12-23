import Seven.Corners
noncomputable section
open Classical RealInnerProductSpace Real
namespace Seven.Eight
variable {a b c : Frame} {p x y z : V} {v : ℝ → V} {s t : ℝ}

abbrev Wheel (a : Frame) (p : V) (v : ℝ → V) (s : ℝ) := Fan a p (v s) (v (s+1))

theorem right_angle (g : Compass p v) (s : ℝ) : ⟪v s,v (s+1)⟫ = 0 := by
  obtain ⟨_,w,rfl⟩ := g.2
  rw [w.dot,show s-(s+1) = -1 by ring,neg_one_mul,cos_neg,cos_pi_div_two]

theorem continuous_circle (g : Compass p v) : Continuous v := by
  obtain ⟨_,w,rfl⟩ := g.2
  unfold Wedge.dir
  fun_prop

theorem wheel_of (g : Compass p v) (h : Pole p v a s) : Wheel a p v s :=
  fan_of h.pole h.starts h.ends (g.hor _).1 (g.hor _).1 (right_angle g _)

theorem wheel_mem (g : Compass p v) (h : Wheel a p v s) (l : s ≤ t) (r : t ≤ s+1) :
    v t ∈ Closed a :=
  sector_mem g (closedV h.vertices.2.1) (closedV h.vertices.2.2) l r

theorem wheel_sep (g : Compass p v) (h : Wheel a p v s) (k : Wheel b p v t)
    (l : s+1 ≤ t) (r : t ≤ s+3) : Sep a b := by
  by_cases e : t ≤ s+2
  · apply frame_sep (closedV h.vertices.2.1) _ (g.hor _).2
    rw [← g.half]
    exact wheel_mem g k e (by linarith)
  · apply frame_sep (closedV h.vertices.2.2) _ (g.hor _).2
    rw [← g.half]
    exact wheel_mem g k (by linarith) (by linarith)

theorem pole_gap (g : Compass p v) (h : Pole p v a s) (k : Pole p v b t)
    (d : Sep a b) (st : s ≤ t) (lo : 0 ≤ s) (hi : t < 4) :
    s+1 ≤ t ∧ t ≤ s+3 := by
  have q := h.split k d
  unfold Crossing.Split at q
  refine ⟨by grind,?_⟩
  by_contra! e
  have f := k.miss d.symm (no_neg (closedV h.pole) g.unit)
    (show t < s+4 by linarith) (by linarith)
  rw [g.full] at f
  exact f (closedV h.starts)

def TripleRow (p : V) (v : ℝ → V) (a b c : Frame) : Prop :=
  ∃ s t u : ℝ, s+1 ≤ t ∧ t+1 ≤ u ∧ u ≤ s+3 ∧
    Wheel a p v s ∧ Wheel b p v t ∧ Wheel c p v u

theorem triple_pack (g : Compass p v) (h : TripleRow p v a b c) : Trio p a b c := by
  obtain ⟨s,t,u,l,m,r,f,k,w⟩ := h
  exact ⟨g.unit,closedV f.vertices.1,closedV k.vertices.1,closedV w.vertices.1,
    wheel_sep g f k l (by linarith),wheel_sep g f w (by linarith) r,
    wheel_sep g k w m (by linarith)⟩

theorem wheel_full (g : Compass p v) (h : Wheel a p v s) : Wheel a p v (s+4) := by
  unfold Wheel
  rw [g.full,show s+4+1=s+1+4 by ring,g.full]
  exact h

theorem triple_order (g : Compass p v) (h : Trio p a b c)
    (ha : Vertex a p) (hb : Vertex b p) (hc : Vertex c p) :
    TripleRow p v a b c ∨ TripleRow p v a c b := by
  obtain ⟨r,lr,hr,f⟩ := pole_locate g ha
  have locate {d : Frame} (hd : Vertex d p) (k : Sep a d) :
      ∃ t, r+1 ≤ t ∧ t ≤ r+3 ∧ Pole p v d t := by
    obtain ⟨t,lt,ht,j⟩ := pole_locate g hd
    rcases le_total r t with e|e
    · have u := pole_gap g f j k e lr ht
      exact ⟨t,u.1,u.2,j⟩
    have u := pole_gap g j f k.symm e lt hr
    refine ⟨t+4,by linarith,by linarith,j.pole,?_,?_,?_,?_,?_⟩
    · rw [g.full]; exact j.starts
    · rw [show t+4+1=t+1+4 by ring,g.full]; exact j.ends
    · intro w l m
      simpa using (show v (w-4+4) ∈ Closed d by rw [g.full]; exact j.mem _ (by linarith) (by linarith))
    · intro w l m
      have o := j.edge (w-4) (by linarith) (by linarith)
      rwa [← g.full (w-4),sub_add_cancel] at o
    · rw [g.full,show t+4+1=t+1+4 by ring,g.full];exact j.cone
  obtain ⟨s,ls,hs,k⟩ := locate hb h.ab
  obtain ⟨t,lt,ht,w⟩ := locate hc h.ac
  rcases k.split w h.bc with d|d
  · exact .inl ⟨r,s,t,ls,d,ht,wheel_of g f,wheel_of g k,wheel_of g w⟩
  · exact .inr ⟨r,t,s,lt,d,hs,wheel_of g f,wheel_of g w,wheel_of g k⟩

end Seven.Eight
