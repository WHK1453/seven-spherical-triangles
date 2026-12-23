import Seven.Three
noncomputable section
open Classical RealInnerProductSpace Real
namespace Seven.Eight
variable {a b c : Frame} {p x y z : V} {v : ℝ → V} {s t : ℝ}

def Fan (a : Frame) (p x y : V) := ∀ z, Vertex a z ↔ z = p ∨ z = x ∨ z = y

theorem Fan.vertices (h : Fan a p x y) : Vertex a p ∧ Vertex a x ∧ Vertex a y :=
  ⟨(h _).mpr (.inl rfl),(h _).mpr (.inr (.inl rfl)),(h _).mpr (.inr (.inr rfl))⟩

theorem Fan.flip (h : Fan a p x y) : Fan a p y x := by
  intro z
  rw [h z]; tauto

theorem Fan.rot (h : Fan a p x y) : Fan a x y p := by
  intro z
  rw [h z];tauto

theorem Fan.mem (h : Fan a p x y) :
    z ∈ Closed a ↔ 0 ≤ ⟪p,z⟫ ∧ 0 ≤ ⟪x,z⟫ ∧ 0 ≤ ⟪y,z⟫ := by
  constructor
  · intro hz
    exact ⟨acute (closedV h.vertices.1) hz,acute (closedV h.vertices.2.1) hz,
      acute (closedV h.vertices.2.2) hz⟩
  · rintro ⟨r,s,t⟩ i
    rcases (h _).mp ⟨i,rfl⟩ with e|e|e
    · rwa [e]
    · rwa [e]
    · rwa [e]

theorem frame_sep (h : x ∈ Closed a) (k : -x ∈ Closed b) (u : ‖x‖ = 1) : Sep a b := by
  apply Set.disjoint_left.mpr
  intro w hw kw
  have t := veryAcute hw h (norm_ne_zero_iff.mp (by simp [u]))
  have r := acute (strict_closed kw) k
  rw [inner_neg_right] at r
  linarith

theorem ne_orth (h : ‖x‖ = 1) (k : ⟪x,y⟫ = 0) : x ≠ y := by
  rintro rfl
  rw [selfU h] at k
  norm_num at k

theorem fan_of (u : Vertex a p) (r : Vertex a x) (s : Vertex a y)
    (px : ⟪p,x⟫ = 0) (py : ⟪p,y⟫ = 0) (xy : ⟪x,y⟫ = 0) : Fan a p x y := by
  have h := ne_orth (pole_unit u) px
  have k := ne_orth (pole_unit u) py
  have m := ne_orth (pole_unit r) xy
  obtain ⟨i,rfl⟩ := u
  obtain ⟨j,rfl⟩ := r
  obtain ⟨l,rfl⟩ := s
  have e := (show ∀ i j l w : I, i ≠ j → i ≠ l → j ≠ l → w = i ∨ w = j ∨ w = l by decide)
  intro z
  constructor
  · rintro ⟨w,rfl⟩
    rcases e i j l w (fun f => h (congrArg a f)) (fun f => k (congrArg a f))
      (fun f => m (congrArg a f)) with rfl|rfl|rfl <;> simp
  · rintro (rfl|rfl|rfl)
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩

theorem edge_pair {i : I} (e : EdgeAt a (p+y) i) (m : p ∈ Closed a)
    (n : y ∈ Closed a) (u : ‖p‖ = 1) (w : ‖y‖ = 1) (d : ⟪p,y⟫ = 0) :
    Fan a p y (a i) ∧ ⟪a i,p⟫ = 0 ∧ ⟪a i,y⟫ = 0 := by
  have t := e.1
  rw [inner_add_right] at t
  have f : ⟪a i,p⟫ = 0 := by linarith [m i,n i]
  have g : ⟪a i,y⟫ = 0 := by linarith [m i,n i]
  have both {r s : V} (mr : r ∈ Closed a) (ms : s ∈ Closed a)
      (ur : ‖r‖ = 1) (us : ‖s‖ = 1) (rs : ⟪r,s⟫ = 0)
      (fr : ⟪a i,r⟫ = 0) (fs : ⟪a i,s⟫ = 0) : Vertex a r := by
    obtain ⟨j,hj⟩ := pos_coord mr (norm_ne_zero_iff.mp (by simp [ur]))
    obtain ⟨l,hl⟩ := pos_coord ms (norm_ne_zero_iff.mp (by simp [us]))
    have ji : j ≠ i := fun h => hj.ne' (h.symm ▸ fr)
    have li : l ≠ i := fun h => hl.ne' (h.symm ▸ fs)
    rw [← a.sum_inner_mul_inner] at rs
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      mul_nonneg (show 0 ≤ ⟪r,a k⟫ by rw [real_inner_comm]; exact mr k) (ms k))).mp rs
    have zl := (mul_eq_zero.mp (hh l (Finset.mem_univ _))).resolve_right hl.ne'
    rw [real_inner_comm] at zl
    have jl : j ≠ l := fun h => hj.ne' (h.symm ▸ zl)
    refine ⟨j,unit_of_support mr ur j (fun k hk => ?_)⟩
    have kl : k = i ∨ k = l := by unfold I at *; omega
    rcases kl with rfl|rfl <;> assumption
  refine ⟨fan_of (both m n u w d f g) (both n m w u ((real_inner_comm _ _).trans d) g f)
    ⟨i,rfl⟩ d ?_ ?_,f,g⟩
  · rwa [real_inner_comm]
  · rwa [real_inner_comm]

theorem pair_shape (h : p ∈ Closed a) (k : y ∈ Closed a) (l : p ∈ Closed b)
    (m : y ∈ Closed b) (d : Sep a b) (u : ‖p‖ = 1) (w : ‖y‖ = 1) (py : ⟪p,y⟫ = 0) :
    ∃ x, Fan a p y x ∧ Fan b p y (-x) ∧ ‖x‖ = 1 ∧ ⟪x,p⟫ = 0 ∧ ⟪x,y⟫ = 0 := by
  obtain ⟨i,e⟩ := axis_sum h k u w (ne_orth u py) (plus_closed l m) d
  obtain ⟨j,f⟩ := axis_sum l m u w (ne_orth u py) (plus_closed h k) d.symm
  obtain ⟨r,t,z⟩ := edge_pair e h k u w py
  refine ⟨a i,r,?_,a.norm_eq_one i,t,z⟩
  rw [two_edges e f d]
  exact (edge_pair f l m u w py).1

end Seven.Eight
