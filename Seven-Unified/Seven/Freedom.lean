import Seven.Finish
noncomputable section
open Classical RealInnerProductSpace Real
namespace Seven.Eight
variable {a b c : Frame} {p x y z : V} {v : ℝ → V} {s t : ℝ}
variable {F : N → Frame} {l : Four} {i j k : N}

theorem gap_equivalence : TripleRow p v a b c ↔ ∃ o g₁ g₂ g₃ : ℝ,
    0 ≤ g₁ ∧ 0 ≤ g₂ ∧ 0 ≤ g₃ ∧ g₁+g₂+g₃ = 1 ∧
    Wheel a p v o ∧ Wheel b p v (o+1+g₁) ∧ Wheel c p v (o+2+g₁+g₂) := by
  constructor
  · rintro ⟨o,l,r,i,j,k,f,m,n⟩
    refine ⟨o,l-o-1,r-l-1,o+3-r,by linarith,by linarith,by linarith,by ring,f,?_,?_⟩
    · rwa [show o+1+(l-o-1)=l by ring]
    · rwa [show o+2+(l-o-1)+(r-l-1)=r by ring]
  · rintro ⟨o,u,w,z,l,m,n,d,r,f,j⟩
    exact ⟨_,_,_,by linarith,by linarith,by linarith,r,f,j⟩

theorem any_gaps (g : Compass p v) (o u w z : ℝ)
    (l : 0 ≤ u) (m : 0 ≤ w) (n : 0 ≤ z) (d : u+w+z = 1) :
    ∃ a b c, Trio p a b c ∧ Wheel a p v o ∧ Wheel b p v (o+1+u) ∧ Wheel c p v (o+2+u+w) := by
  obtain ⟨a,_,ha⟩ := blade g o
  obtain ⟨b,_,hb⟩ := blade g (o+1+u)
  obtain ⟨c,_,hc⟩ := blade g (o+2+u+w)
  exact ⟨a,b,c,triple_pack g (gap_equivalence.mpr ⟨o,u,w,z,l,m,n,d,ha,hb,hc⟩),ha,hb,hc⟩

theorem any_tilt (g : Compass p v) (s : ℝ) (l : 0 < s) (u : s < 1) :
    ∃ a b c w, Trio p a b c ∧ Hinged p a b (v 1) w ∧ w 0 = v 0 ∧
      Wheel c (-(v 1)) w s ∧ ¬ Vertex c p := by
  obtain ⟨a,_,ha⟩ := blade g 0
  obtain ⟨b,_,hb⟩ := blade g 1
  let w := fun t : ℝ => cos (t*(π/2)) • v 0 + sin (t*(π/2)) • p
  have xy : ⟪v 0,v 1⟫ = 0 := by simpa using right_angle g 0
  have gw : Compass (-(v 1)) w := axes (by rw [norm_neg,(g.hor 1).2])
    (g.hor 0).2 g.unit
    (by rw [inner_neg_left,real_inner_comm,xy,neg_zero])
    (by rw [inner_neg_left,real_inner_comm,(g.hor 1).1,neg_zero])
    (by rw [real_inner_comm,(g.hor 0).1])
  have w0 : w 0 = v 0 := by simp [w]
  have w1 : w 1 = p := by simp [w]
  obtain ⟨c,_,hc⟩ := blade gw s
  have j : Hinged p a b (v 1) w := by
    refine ⟨gw,w1,?_,?_⟩
    · rw [w0];simpa using ha.flip
    · have hv : v (1+1) = -v 0 := by convert g.half 0 using 2; norm_num
      rw [w0,← hv];exact hb
  have k : Tilt p a b c := ⟨_,_,_,j,l,u,hc⟩
  exact ⟨a,b,c,w,k.pack,j,w0,hc,k.edge.2.2.1⟩

theorem tilt_coordinates (h : Hinged p a b y v) (s : ℝ) :
    v s = cos (s*(π/2)) • v 0 + sin (s*(π/2)) • p ∧
    v (s+1) = -sin (s*(π/2)) • v 0 + cos (s*(π/2)) • p := by
  constructor
  · exact (circle_formula h.circle s).trans (by rw [h.atOne])
  · rw [circle_formula h.circle (s+1),h.atOne,add_mul,one_mul,cos_add,sin_add,
      cos_pi_div_two,sin_pi_div_two]
    simp

theorem arbitrary_replacement (h : Cap F p l) (r : Rest l i j k) (g : Compass (-p) v) :
    Cap (paste F i j k a b c) p l ↔ Forms (-p) v a b c :=
  (replace_three h r).trans (classification g)

end Seven.Eight
