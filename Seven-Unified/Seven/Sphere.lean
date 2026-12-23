import Seven.Tiling

noncomputable section
open RealInnerProductSpace
namespace Seven

abbrev S := {x : V // ‖x‖ = 1}

def Hull (v : I → V) : Set V :=
  {x | ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i • v i = x}
def Triangle (v : I → V) : Set S := Subtype.val ⁻¹' Hull v

variable {v : I → V} {q : ℝ} {x : V}

theorem cone_interior (h : LinearIndependent ℝ v) : interior (Hull v) = Inside v := by
  let b := Module.Basis.mk h (le_of_eq (h.span_eq_top_of_card_eq_finrank (by simp [V])).symm)
  let f := b.equivFun.toContinuousLinearEquiv.toHomeomorph
  have rep (w : I → ℝ) (y : V) : (∑ i, w i • v i) = y ↔ w = f y := by
    have e := b.equivFun.symm_apply_eq (x := w) (y := y)
    rw [Module.Basis.equivFun_symm_apply] at e
    simpa only [b,Module.Basis.mk_apply] using e
  have eq : Hull v = f ⁻¹' (Set.univ.pi fun _ : I => Set.Ici (0 : ℝ)) := by
    ext y
    simp only [Hull, Set.mem_setOf_eq, rep, Set.mem_preimage,Set.mem_pi,
      Set.mem_univ, Set.mem_Ici, forall_const,exists_eq_right]
  rw [eq,← f.preimage_interior,interior_pi_set (Set.finite_univ)]
  ext y
  simp only [Inside, Set.mem_setOf_eq, rep,Set.mem_preimage,Set.mem_pi,
    Set.mem_univ,interior_Ici,Set.mem_Ioi,forall_const,exists_eq_right]

theorem hull_scale (h : x ∈ Hull v) {r : ℝ} (hr : 0 ≤ r) : r • x ∈ Hull v := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨fun i => r*w i, fun i => mul_nonneg hr (hw i), by simp [Finset.smul_sum,smul_smul]⟩

theorem inside_scale (h : x ∈ Inside v) {r : ℝ} (hr : 0 < r) : r • x ∈ Inside v := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨fun i => r*w i, fun i => mul_pos hr (hw i), by simp [Finset.smul_sum,smul_smul]⟩

theorem normalized (h : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  have hp := norm_pos_iff.mpr h
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

theorem triangle_interior (h : LinearIndependent ℝ v) :
    interior (Triangle v) = (Subtype.val : S → V) ⁻¹' Inside v := by
  rw [← cone_interior h]
  refine Set.Subset.antisymm ?_
    (interior_maximal (Set.preimage_mono interior_subset) (isOpen_interior.preimage continuous_subtype_val))
  intro z hz
  obtain ⟨u,hu,he⟩ := (isOpen_induced_iff (f := (Subtype.val : S → V))).mp
    (show IsOpen (interior (Triangle v)) from isOpen_interior)
  have hx : z.val ∈ u := by
    change z ∈ (Subtype.val : S → V) ⁻¹' u
    rwa [he]
  have hn : z.val ≠ 0 := norm_ne_zero_iff.mp (by rw [z.property];norm_num)
  have hf : ContinuousAt (fun y : V => ‖y‖⁻¹ • y) z.val :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul continuousAt_id
  have hr := hf.eventually_mem (s := u) (hu.mem_nhds (by simpa [z.property] using hx))
  change z.val ∈ interior (Hull v)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hr,continuousAt_id.eventually_ne hn] with y hy hy'
  change y ≠ 0 at hy'
  let w : S := ⟨_,normalized hy'⟩
  have hw : w ∈ interior (Triangle v) := by rw [← he]; exact hy
  have hg : ‖y‖⁻¹ • y ∈ Hull v := (show w ∈ Triangle v from interior_subset hw)
  simpa only [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy'),one_smul]
    using hull_scale hg (norm_nonneg y)

def SphericalPack (t : N → I → V) (r : ℝ) : Prop :=
  (∀ i, Equi (t i) r) ∧ ∀ ⦃i j⦄, i ≠ j →
    Disjoint (interior (Triangle (t i))) (interior (Triangle (t j)))

theorem spherical_iff {t : N → I → V} : SphericalPack t q ↔ TriPack t q := by
  constructor
  · rintro ⟨ht,hd⟩
    refine ⟨ht,fun i j hij => Set.disjoint_left.mpr ?_⟩
    intro y hi hj
    have hn : y ≠ 0 := by
      rintro rfl
      obtain ⟨w,hw,he⟩ := hi
      exact (hw 0).ne' (Fintype.linearIndependent_iff.mp (ht i).independent w he 0)
    have e := hd hij
    rw [triangle_interior (ht i).independent,triangle_interior (ht j).independent] at e
    have hp := inv_pos.mpr (norm_pos_iff.mpr hn)
    let z : S := ⟨_,normalized hn⟩
    have hi' : z ∈ (Subtype.val : S → V) ⁻¹' Inside (t i) := inside_scale hi hp
    have hj' : z ∈ (Subtype.val : S → V) ⁻¹' Inside (t j) := inside_scale hj hp
    exact Set.disjoint_left.mp e hi' hj'
  · rintro ⟨ht,hd⟩
    refine ⟨ht,fun i j hij => ?_⟩
    rw [triangle_interior (ht i).independent,triangle_interior (ht j).independent]
    exact Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp (hd hij) hx hy)

theorem hull_frame (b : Frame) : Hull b = Closed b := by
  ext y
  constructor
  · rintro ⟨w,hw,rfl⟩ i
    simpa [inner_sum,real_inner_smul_right,b.inner_eq_ite] using hw i
  · intro hx
    exact ⟨_,hx,b.sum_repr' y⟩

def SphericalTiles (t : N → I → V) : Prop :=
  ∃ p : S, ∃ s : Four, (∀ i, ∃ k, t (s i) k = p.val) ∧
    (∀ y : S, 0 ≤ ⟪p.val,y.val⟫ ↔ ∃ i, y ∈ Triangle (t (s i))) ∧
    (∀ j, j ∉ Set.range s → ∀ y ∈ Triangle (t j), ⟪p.val,y.val⟫ ≤ 0)

theorem to_sphere {F : N → Frame} (h : Tiles F) : SphericalTiles (fun i => ⇑(F i)) := by
  obtain ⟨p,s,hv,hc,ho⟩ := h
  have hu : ‖p‖ = 1 := by
    obtain ⟨i,rfl⟩ := hv 0
    exact (F (s 0)).norm_eq_one i
  refine ⟨⟨p,hu⟩,s,hv,fun y => ?_,fun j hj y hy => ?_⟩
  · simpa only [Triangle,Set.mem_preimage,hull_frame] using hc y.val
  · exact ho j hj y.val (by simpa only [Triangle,Set.mem_preimage,hull_frame] using hy)

end Seven
