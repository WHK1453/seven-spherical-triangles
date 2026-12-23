import Seven.Eight
noncomputable section
open Classical RealInnerProductSpace Real
namespace Seven.Eight
variable {F : N → Frame} {l : Four} {i j k : N} {q : S}

theorem north_alone (f : Full (pts F) q l)
    (d : ∀ t u, t ≠ u → Sep (F (l t)) (F (l u)))
    (r : Rest l i j k) {v : ℝ → V} (g : Compass (-q.val) v) :
    Packing F ↔ Forms (-q.val) v (F i) (F j) (F k) := by
  rw [← classification g]
  constructor
  · intro h
    exact ((cap_iff h q l).mp f).trio r
  intro a
  have h (t) : q.val ∈ Closed (F (l t)) := by
    intro b
    rw [real_inner_comm]
    apply (f ⟨F (l t) b,(F (l t)).norm_eq_one b⟩).mpr
    refine ⟨t,?_⟩
    change F (l t) b ∈ Hull (F (l t))
    rw [hull_frame]
    exact vertex_closed _ _
  have c (t) (n) (hn : n ∉ Set.range l) : Sep (F (l t)) (F n) := by
    refine frame_sep (h t) ?_ q.property
    rcases (r.other _).mp hn with rfl|rfl|rfl
    · exact a.one
    · exact a.two
    · exact a.three
  intro m n ne
  by_cases hm : m ∈ Set.range l
  · obtain ⟨t,rfl⟩ := hm
    by_cases hn : n ∈ Set.range l
    · obtain ⟨u,rfl⟩ := hn
      exact d t u (fun e => ne (congrArg l e))
    exact c _ _ hn
  by_cases hn : n ∈ Set.range l
  · obtain ⟨u,rfl⟩ := hn
    exact (c _ _ hm).symm
  exact r.pair a hm hn ne

theorem no_reorientation (h : Packing F) (k : ¬ Strong (pts F))
    {G : N → Frame} (b : Packing G) (T : V ≃ V)
    (e : ∀ n j, G n j = T (F n j)) : ¬ Strong (pts G) := by
  intro w
  obtain ⟨p,m,c,z,d⟩ := (strong_iff b).mp w
  have pull (n : N) (x : V) (u : Vertex (G n) x) : Vertex (F n) (T.symm x) := by
    obtain ⟨j,rfl⟩ := u
    exact ⟨j,by rw [e,T.symm_apply_apply]⟩
  exact k ((strong_iff h).mpr ⟨T.symm p,m,⟨h,fun t => pull _ _ (c.north t)⟩,
    T.symm z,fun n hn => pull _ _ (d n hn)⟩)

variable {p : V} {v : ℝ → V}

theorem deleted_south (h : Cap F p l) (d : Deleted F) (n : N)
    (hn : n ∉ Set.range l) : Vertex (F n) (-p) := by
  obtain ⟨_,_,_,u,_⟩ := d
  exact (grid_sign (u (l 0)) (u n) (h.north 0)).resolve_left
    (fun a => no_neg (closedV a) h.unit (h.south hn))

theorem axial_obstruction (h : Cap F p l) (out : k ∉ Set.range l)
    (miss : ¬ Vertex (F k) (-p)) {G : N → Frame} (b : Packing G)
    (fixed : ∀ t, G (l t) = F (l t)) (T : V ≃ V) (axis : T (-p) = -p)
    (e : ∀ j, G k j = T (F k j)) : ¬ Deleted G := by
  intro d
  have c : Cap G p l := ⟨b,fun t => by rw [fixed]; exact h.north t⟩
  obtain ⟨j,u⟩ := deleted_south c d k out
  exact miss ⟨j,T.injective ((e j).symm.trans (u.trans axis.symm))⟩

set_option maxHeartbeats 1500000 in
theorem exact_counter_model (g : Compass p v) :
    ∃ (F : N → Frame) (w : ℝ → V), Slant F p first 4 5 6 (v 1) w (1/2) ∧
      w 0 = v 0 ∧ (∀ t, ¬Vertex (F (first t)) (v 1)) ∧
      Wheel (F 0) p v (1/2) ∧ Wheel (F 1) p v (3/2) ∧
      Wheel (F 2) p v (5/2) ∧ Wheel (F 3) p v (7/2) ∧ ¬Rigid F := by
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
  exact ⟨F,w,sl,w0,hn,a,b,c,d,fun h => not_exists.mpr hn (sl.rigid_iff.mp h)⟩

end Seven.Eight
