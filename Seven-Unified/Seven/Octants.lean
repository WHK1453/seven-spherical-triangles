import Seven.Imports

noncomputable section
open RealInnerProductSpace
namespace Seven

abbrev I := Fin 3
abbrev N := Fin 7
abbrev V := EuclideanSpace ℝ I
abbrev Frame := OrthonormalBasis I ℝ V

def Closed (b : Frame) : Set V := {x | ∀ i, 0 ≤ ⟪b i, x⟫}
def Strict (b : Frame) : Set V := {x | ∀ i, 0 < ⟪b i, x⟫}
def Vertex (b : Frame) (p : V) : Prop := ∃ i, b i = p
def Packing (b : N → Frame) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → Disjoint (Strict (b i)) (Strict (b j))

theorem frame_of {v : I → V} (h : Orthonormal ℝ v) : ∃ b : Frame, ⇑b = v := by
  have h' := h.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [V])
  exact ⟨OrthonormalBasis.mk h (le_of_eq h'.symm), OrthonormalBasis.coe_mk _ _⟩

theorem vertex_closed (b : Frame) (i : I) : b i ∈ Closed b := by
  intro j
  rw [b.inner_eq_ite]
  split <;> norm_num

theorem strict_closed {b : Frame} {x : V} (h : x ∈ Strict b) : x ∈ Closed b :=
  fun i => (h i).le

theorem strict_ne {b : Frame} {x : V} (h : x ∈ Strict b) : x ≠ 0 := by
  rintro rfl
  simpa using h 0

theorem pos_coord {b : Frame} {x : V} (h : x ∈ Closed b) (hx : x ≠ 0) :
    ∃ i, 0 < ⟪b i, x⟫ := by
  by_contra! h'
  have hz : ∀ i, ⟪b i, x⟫ = 0 := fun i => le_antisymm (h' i) (h i)
  apply hx
  simpa only [hz, zero_smul, Finset.sum_const_zero] using (b.sum_repr' x).symm

theorem acute {b : Frame} {x y : V} (hx : x ∈ Closed b) (hy : y ∈ Closed b) :
    0 ≤ ⟪x, y⟫ := by
  rw [← b.sum_inner_mul_inner x y]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by rw [real_inner_comm]; exact hx i) (hy i)

theorem veryAcute {b : Frame} {x y : V} (hx : x ∈ Strict b) (hy : y ∈ Closed b)
    (hn : y ≠ 0) : 0 < ⟪x, y⟫ := by
  rw [← b.sum_inner_mul_inner x y]
  obtain ⟨j, hj⟩ := pos_coord hy hn
  refine Finset.sum_pos' (fun i _ => mul_nonneg ?_ (hy i)) ⟨j, Finset.mem_univ _, mul_pos ?_ hj⟩
  · rw [real_inner_comm]; exact (hx i).le
  · rw [real_inner_comm]; exact hx j

theorem hemisphere (b : Frame) (p : V) :
    (∀ x ∈ Closed b, 0 ≤ ⟪p, x⟫) ↔ p ∈ Closed b := by
  exact ⟨fun h i => by rw [real_inner_comm]; exact h _ (vertex_closed b i),
    fun hp _ hx => acute hp hx⟩

theorem closed_convex (b : Frame) : Convex ℝ (Closed b) := by
  intro x hx y hy s t hs ht _ i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg hs (hx i)) (mul_nonneg ht (hy i))

theorem strict_open (b : Frame) : IsOpen (Strict b) := by
  simp only [Strict, Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_const.inner continuous_id)

theorem centre (b : Frame) : (∑ i, b i) ∈ Strict b := by
  intro i
  simp [inner_sum, b.inner_eq_ite]

theorem small_step {b : Frame} {x y : V} (hx : x ∈ Closed b)
    (hy : ∀ i, ⟪b i, x⟫ = 0 → 0 < ⟪b i, y⟫) :
    ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), x + t • y ∈ Strict b := by
  apply Filter.eventually_all.mpr
  intro i
  rcases (hx i).eq_or_lt with he|hp
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [inner_add_right, real_inner_smul_right, ← he, zero_add]
    exact mul_pos ht (hy i he.symm)
  · have hc : Continuous (fun t : ℝ => ⟪b i, x + t • y⟫) :=
      continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
    exact (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
      (lt_mem_nhds (by simpa using hp))

theorem mixed {a b : Frame} (h : Disjoint (Strict a) (Strict b)) :
    Disjoint (Strict a) (Closed b) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  let c := ∑ i, b i
  have hc : Continuous (fun t : ℝ => x + t • c) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ha := (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
    ((strict_open a).eventually_mem (by simpa using hx : x + (0:ℝ) • c ∈ Strict a))
  obtain ⟨t, ht, hu⟩ := (ha.and (small_step (y := c) hy (fun i _ => centre b i))).exists
  exact Set.disjoint_left.mp h ht hu

theorem antipodal {a b : Frame} (h : Disjoint (Strict a) (Strict b)) :
    ∃ x : V, x ≠ 0 ∧ x ∈ Closed a ∧ -x ∈ Closed b := by
  have sub (e : Frame) : Strict e ⊆ interior (Closed e) :=
    interior_maximal (fun _ hx => strict_closed hx) (strict_open e)
  have sub' : interior (Closed b) ⊆ Strict b := by
    intro x hx i
    have hn := interior_subset hx i
    by_contra! hn'
    have hc : Continuous (fun t : ℝ => x - t • b i) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hh := (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
      (isOpen_interior.eventually_mem (by simpa using hx :
        x - (0:ℝ) • b i ∈ interior (Closed b)))
    obtain ⟨t, ht, ht'⟩ := (hh.and (Filter.eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    have h0 : 0 < t := ht'
    have hh' := interior_subset ht i
    rw [inner_sub_right, real_inner_smul_right, b.inner_eq_ite, if_pos rfl] at hh'
    linarith
  obtain ⟨f,u,hf,hb,ha⟩ := geometric_hahn_banach_of_nonempty_interior
    (closed_convex b) (closed_convex a) (Disjoint.mono_left sub' (mixed h.symm))
    ⟨_, sub b (centre b)⟩ ⟨_, vertex_closed a 0⟩
  have hz (e : Frame) : (0 : V) ∈ Closed e := fun i => by simp
  have hu := le_antisymm (ha 0 (hz a)) (hb 0 (hz b))
  rw [map_zero] at hu
  subst u
  let x := (InnerProductSpace.toDual ℝ V).symm f
  refine ⟨x, ?_, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (LinearIsometryEquiv.injective _)).mpr hf
  · intro i
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    exact ha _ (vertex_closed a i)
  · intro i
    rw [inner_neg_right, real_inner_comm, InnerProductSpace.toDual_symm_apply]
    exact neg_nonneg.mpr (hb _ (vertex_closed b i))

end Seven
