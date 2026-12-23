import Seven
noncomputable section
open Classical RealInnerProductSpace Real
namespace Seven.Eight
variable {a b c : Frame} {p x y z : V} {v : ℝ → V} {s t : ℝ}

abbrev Sep (a b : Frame) := Disjoint (Strict a) (Strict b)
structure Trio (p : V) (a b c : Frame) : Prop where
  unit : ‖p‖ = 1
  one : p ∈ Closed a
  two : p ∈ Closed b
  three : p ∈ Closed c
  ab : Sep a b
  ac : Sep a c
  bc : Sep b c

theorem Trio.rot (h : Trio p a b c) : Trio p b c a :=
  ⟨h.unit,h.two,h.three,h.one,h.bc,h.ab.symm,h.ac.symm⟩
theorem Trio.flip (h : Trio p a b c) : Trio p b a c :=
  ⟨h.unit,h.two,h.one,h.three,h.ab.symm,h.bc,h.ac⟩

theorem closedV (h : Vertex a p) : p ∈ Closed a := by
  obtain ⟨i,rfl⟩ := h
  exact vertex_closed a i

theorem selfU (h : ‖x‖ = 1) : ⟪x,x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,h,one_pow]

theorem no_neg (h : x ∈ Closed a) (u : ‖x‖ = 1) : -x ∉ Closed a := by
  intro k
  have l := acute h k
  rw [inner_neg_right,selfU u] at l
  norm_num at l

theorem boundary (h : x ∈ Closed a) (g : x ∈ Closed b) (d : Sep a b) :
    ∃ i, ⟪a i,x⟫ = 0 := by
  by_contra! he
  exact Set.disjoint_left.mp (mixed d) (fun i => lt_of_le_of_ne (h i) (he i).symm) g

theorem two_edges {i j : I} (e : EdgeAt a x i) (f : EdgeAt b x j) (d : Sep a b) :
    -a i = b j := by
  have u := e.opposite f.mem d
  have hu : ⟪x,-a i⟫ = 0 := by rw [inner_neg_right,real_inner_comm,e.1,neg_zero]
  symm
  apply unit_of_support u (by rw [norm_neg,a.norm_eq_one])
  intro l hl
  rw [← b.sum_inner_mul_inner] at hu
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
    mul_nonneg (show 0 ≤ ⟪x,b r⟫ by rw [real_inner_comm]; exact f.mem r) (u r))).mp hu
  exact (mul_eq_zero.mp (hh l (Finset.mem_univ _))).resolve_left
    (by rw [real_inner_comm]; exact (f.2 l hl).ne')

theorem plus_closed (h : x ∈ Closed a) (k : y ∈ Closed a) : x+y ∈ Closed a :=
  fun i => by rw [inner_add_right];exact add_nonneg (h i) (k i)

theorem axis_sum (h : x ∈ Closed a) (k : y ∈ Closed a) (u : ‖x‖ = 1) (w : ‖y‖ = 1)
    (ne : x ≠ y) (m : x+y ∈ Closed b) (d : Sep a b) : ∃ i, EdgeAt a (x+y) i := by
  obtain ⟨i,hi⟩ := boundary (plus_closed h k) m d
  refine ⟨i,hi,fun j ji => ?_⟩
  by_contra! hn
  obtain ⟨l,hl⟩ := (show ∀ i j : I, j ≠ i → ∃ l : I, ∀ r, r ≠ l → r = i ∨ r = j by decide) i j ji
  have hz (r) (hr : r ≠ l) : ⟪a r,x⟫ = 0 ∧ ⟪a r,y⟫ = 0 := by
    have z : ⟪a r,x+y⟫ ≤ 0 := (hl r hr).elim (fun e => e.symm ▸ hi.le) (fun e => e.symm ▸ hn)
    rw [inner_add_right] at z
    constructor <;> linarith [h r,k r]
  exact ne ((unit_of_support h u l (fun r hr => (hz r hr).1)).symm.trans
    (unit_of_support k w l (fun r hr => (hz r hr).2)))

theorem Trio.unique (h : Trio p a b c) (u : ‖x‖ = 1) (ha : x ∈ Closed a)
    (hb : x ∈ Closed b) (hc : x ∈ Closed c) : x = p := by
  by_contra ne
  obtain ⟨i,e⟩ := axis_sum ha h.one u h.unit ne (plus_closed hb h.two) h.ab
  obtain ⟨j,f⟩ := axis_sum hb h.two u h.unit ne (plus_closed ha h.one) h.ab.symm
  have m := e.opposite (plus_closed hc h.three) h.ac
  rw [two_edges e f h.ab] at m
  exact no_neg m (b.norm_eq_one j) (f.opposite (plus_closed hc h.three) h.bc)

theorem Trio.hemisphere_unique (h : Trio p a b c) (u : ‖x‖ = 1)
    (ha : ∀ w ∈ Closed a, 0 ≤ ⟪x,w⟫) (hb : ∀ w ∈ Closed b, 0 ≤ ⟪x,w⟫)
    (hc : ∀ w ∈ Closed c, 0 ≤ ⟪x,w⟫) : x = p :=
  h.unique u ((hemisphere _ _).mp ha) ((hemisphere _ _).mp hb) ((hemisphere _ _).mp hc)

end Seven.Eight
