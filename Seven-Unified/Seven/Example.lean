import Seven.Criterion
noncomputable section
open Classical RealInnerProductSpace Real
namespace Seven.Eight
variable {a b c : Frame} {p x y z : V} {v : ℝ → V} {s t : ℝ}
variable {F : N → Frame} {l : Four} {i j k : N}

def first : Four := ⟨fun i => ⟨i.val,by omega⟩,fun i j h => Fin.ext (congrArg (fun t : N => t.val) h)⟩

theorem last_three : Rest first 4 5 6 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro n
  simp only [Set.mem_range,not_exists]
  fin_cases n <;> decide

theorem miss_half (g : Compass p v) (h : Wheel a p v s)
    (z : s = 1/2 ∨ s = 3/2 ∨ s = 5/2 ∨ s = 7/2) : ¬Vertex a (v 1) := by
  intro e
  rcases (h _).mp e with f|f|f
  · exact ne_orth g.unit (g.hor 1).1 f.symm
  · have c := g.inj (by grind) (by grind) f
    grind
  · have c := g.inj (by grind) (by grind) f
    grind

set_option maxHeartbeats 1500000 in
theorem counter_model (g : Compass p v) :
    ∃ (F : N → Frame) (w : ℝ → V), Slant F p first 4 5 6 (v 1) w (1/2) ∧
      w 0 = v 0 ∧ (∀ t, ¬Vertex (F (first t)) (v 1)) ∧ ¬Rigid F := by
  obtain ⟨A,_,a⟩ := blade g (1/2)
  obtain ⟨B,_,b⟩ := blade g (3/2)
  obtain ⟨C,_,c⟩ := blade g (5/2)
  obtain ⟨D,_,d⟩ := blade g (7/2)
  obtain ⟨E,_,e⟩ := blade g.neg 0
  obtain ⟨G,_,f⟩ := blade g.neg 1
  let w := fun t : ℝ => cos (t*(π/2)) • v 0 + sin (t*(π/2)) • (-p)
  have xy : ⟪v 0,v 1⟫ = 0 := by simpa using right_angle g 0
  have gw : Compass (-(v 1)) w := axes (by rw [norm_neg,(g.hor 1).2])
    (g.hor 0).2 (by rw [norm_neg,g.unit])
    (by rw [inner_neg_left,real_inner_comm,xy,neg_zero])
    (by rw [inner_neg_left,inner_neg_right,real_inner_comm,(g.hor 1).1,neg_zero,neg_zero])
    (by rw [inner_neg_right,real_inner_comm,(g.hor 0).1,neg_zero])
  have w0 : w 0 = v 0 := by simp [w]
  have w1 : w 1 = -p := by simp [w]
  obtain ⟨H,_,m⟩ := blade gw (1/2)
  have j : Hinged (-p) E G (v 1) w := by
    refine ⟨gw,w1,?_,?_⟩
    · rw [w0];simpa using e.flip
    · have hv : v (1+1) = -v 0 := by convert g.half 0 using 2; norm_num
      rw [w0,← hv];exact f
  let F : N → Frame := ![A,B,C,D,E,G,H]
  have hp (t) : Vertex (F (first t)) p := by
    fin_cases t
    · exact a.vertices.1
    · exact b.vertices.1
    · exact c.vertices.1
    · exact d.vertices.1
  have sep (t u) (ne : t ≠ u) : Sep (F (first t)) (F (first u)) := by
    fin_cases t <;> fin_cases u
    · exact (ne rfl).elim
    · exact (wheel_sep g a b (by norm_num) (by norm_num))
    · exact (wheel_sep g a c (by norm_num) (by norm_num))
    · exact (wheel_sep g a d (by norm_num) (by norm_num))
    · exact (wheel_sep g a b (by norm_num) (by norm_num)).symm
    · exact (ne rfl).elim
    · exact (wheel_sep g b c (by norm_num) (by norm_num))
    · exact (wheel_sep g b d (by norm_num) (by norm_num))
    · exact (wheel_sep g a c (by norm_num) (by norm_num)).symm
    · exact (wheel_sep g b c (by norm_num) (by norm_num)).symm
    · exact (ne rfl).elim
    · exact (wheel_sep g c d (by norm_num) (by norm_num))
    · exact (wheel_sep g a d (by norm_num) (by norm_num)).symm
    · exact (wheel_sep g b d (by norm_num) (by norm_num)).symm
    · exact (wheel_sep g c d (by norm_num) (by norm_num)).symm
    · exact (ne rfl).elim
  have top := assemble last_three hp sep (j.pack m (by norm_num) (by norm_num))
  have sl : Slant F p first 4 5 6 (v 1) w (1/2) := ⟨top,last_three,j,by norm_num,by norm_num,m⟩
  have hn (t) : ¬Vertex (F (first t)) (v 1) := by
    fin_cases t
    · exact miss_half g a (by norm_num)
    · exact miss_half g b (by norm_num)
    · exact miss_half g c (by norm_num)
    · exact miss_half g d (by norm_num)
  exact ⟨F,w,sl,w0,hn,fun h => not_exists.mpr hn (sl.rigid_iff.mp h)⟩

theorem example_exists : ∃ F : N → Frame, Packing F ∧ ¬Rigid F := by
  let b := EuclideanSpace.basisFun I ℝ
  obtain ⟨v,g,_⟩ := pole_anchor (a:=b) (p:=b 0) ⟨0,rfl⟩
  obtain ⟨F,_,h,_,_,n⟩ := counter_model g
  exact ⟨F,h.cap.pack,n⟩

end Seven.Eight
