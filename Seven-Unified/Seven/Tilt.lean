import Seven.Circle
noncomputable section
open Classical RealInnerProductSpace Real
namespace Seven.Eight
variable {a b c : Frame} {p x y z : V} {v : ℝ → V} {s t : ℝ}

structure Hinged (p : V) (a b : Frame) (y : V) (v : ℝ → V) : Prop where
  circle : Compass (-y) v
  atOne : v 1 = p
  left : Fan a p y (v 0)
  right : Fan b p y (-(v 0))

def Tilt (p : V) (a b c : Frame) :=
  ∃ y v s, Hinged p a b y v ∧ 0 < s ∧ s < 1 ∧ Wheel c (-y) v s

theorem circle_formula (g : Compass p v) (t : ℝ) :
    v t = cos (t * (π/2)) • v 0 + sin (t * (π/2)) • v 1 := by
  obtain ⟨_,w,rfl⟩ := g.2
  simp [Wedge.dir]

theorem Hinged.pack (h : Hinged p a b y v) (r : Wheel c (-y) v s)
    (l : 0 ≤ s) (u : s ≤ 1) : Trio p a b c := by
  have g := h.circle
  have w : ‖y‖ = 1 := by simpa using g.unit
  refine ⟨pole_unit h.left.vertices.1,closedV h.left.vertices.1,closedV h.right.vertices.1,
    ?_,frame_sep (closedV h.left.vertices.2.2) (closedV h.right.vertices.2.2) (g.hor _).2,
    frame_sep (closedV h.left.vertices.2.1) (closedV r.vertices.1) w,
    frame_sep (closedV h.right.vertices.2.1) (closedV r.vertices.1) w⟩
  rw [← h.atOne]; exact wheel_mem g r u (by linarith)

theorem Tilt.pack (h : Tilt p a b c) : Trio p a b c := by
  obtain ⟨_,_,_,f,l,u,r⟩ := h
  exact f.pack r l.le u.le

theorem Tilt.edge (h : Tilt p a b c) :
    Vertex a p ∧ Vertex b p ∧ ¬Vertex c p ∧ ∃ i, EdgeAt c p i := by
  have tr := h.pack
  obtain ⟨y,v,s,f,l,u,r⟩ := h
  have g := f.circle
  have hn : ¬Vertex c p := by
    rw [r p,← f.atOne]
    rintro (e|e|e)
    · exact ne_orth g.unit (g.hor 1).1 e.symm
    · linarith [g.inj (by linarith) (by linarith) e]
    · linarith [g.inj (by linarith) (by linarith) e]
  exact ⟨f.left.vertices.1,f.right.vertices.1,hn,
    (boundary_kind tr.three tr.unit
      (fun hc => Set.disjoint_left.mp (mixed tr.ac.symm) hc tr.one)).resolve_left hn⟩

theorem tilt_of (h : Trio p a b c) (hn : ¬Vertex c p) : Tilt p a b c := by
  obtain ⟨i,e⟩ := (boundary_kind h.three h.unit
    (fun hc => Set.disjoint_left.mp (mixed h.ac.symm) hc h.one)).resolve_left hn
  let y := -c i
  have py : ⟪p,y⟫ = 0 := by unfold y;rw [inner_neg_right,real_inner_comm,e.1,neg_zero]
  have uy : ‖y‖ = 1 := by simp [y,c.norm_eq_one]
  obtain ⟨x,f,k,ux,xp,xy⟩ := pair_shape h.one (e.opposite h.one h.ac.symm) h.two
    (e.opposite h.two h.bc.symm) h.ab h.unit uy py
  let w := fun t : ℝ => cos (t*(π/2)) • x + sin (t*(π/2)) • p
  have g : Compass (-y) w := axes (by simp [uy]) ux h.unit
    (by rw [inner_neg_left,real_inner_comm];simp [y] at xy ⊢;exact xy)
    (by rw [inner_neg_left,real_inner_comm,py,neg_zero]) xp
  have z : w 0 = x := by simp [w]
  have o : w 1 = p := by simp [w]
  have hc : Vertex c (-y) := ⟨i,by simp [y]⟩
  obtain ⟨s,l,u,r⟩ := pole_locate g hc
  have d := acute (closedV r.starts) h.three
  have j := acute (closedV r.ends) h.three
  rw [← o] at d j
  have ss : s ≤ 2 := by
    by_contra! bad
    exact (g.minus (by linarith) (by linarith)).not_ge d
  have sk : s ≤ 1 := by
    by_contra! bad
    exact (g.minus (by linarith) (by linarith)).not_ge j
  refine ⟨y,w,s,⟨g,o,by rwa [z],by rwa [z]⟩,l.lt_of_ne ?_,sk.lt_of_ne ?_,wheel_of g r⟩
  · intro eq
    apply hn
    simpa [← eq,o] using r.ends
  · intro eq
    apply hn
    simpa [eq,o] using r.starts

def Forms (p : V) (v : ℝ → V) (a b c : Frame) :=
  TripleRow p v a b c ∨ TripleRow p v a c b ∨
  Tilt p a b c ∨ Tilt p b c a ∨ Tilt p c a b

theorem classification (g : Compass p v) : Trio p a b c ↔ Forms p v a b c := by
  constructor
  · intro h
    by_cases hc : Vertex c p
    · by_cases ha : Vertex a p
      · by_cases hb : Vertex b p
        · rcases triple_order g h ha hb hc with k|k
          · exact .inl k
          · exact .inr (.inl k)
        exact .inr (.inr (.inr (.inr (tilt_of h.rot.rot hb))))
      exact .inr (.inr (.inr (.inl (tilt_of h.rot ha))))
    exact .inr (.inr (.inl (tilt_of h hc)))
  · rintro (h|h|h|h|h)
    · exact triple_pack g h
    · exact (triple_pack g h).rot.rot.flip
    · exact h.pack
    · exact h.pack.rot.rot
    · exact h.pack.rot

end Seven.Eight
