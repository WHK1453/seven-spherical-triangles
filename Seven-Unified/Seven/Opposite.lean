import Seven.Singleton
import Seven.Tiling
noncomputable section
open RealInnerProductSpace
namespace Seven

variable {a b c : Frame} {p x : V} {i j : I}

theorem twoEdges (ha : EdgeAt a p i) (hb : EdgeAt b p j)
    (hd : Disjoint (Strict a) (Strict b)) : -a i = b j := by
  have hv := ha.opposite hb.mem hd
  symm
  refine unit_of_support hv (by rw [norm_neg,a.norm_eq_one]) _ ?_
  have hu : ⟪p,-a i⟫ = 0 := by rw [inner_neg_right,real_inner_comm,ha.1,neg_zero]
  rw [← b.sum_inner_mul_inner] at hu
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
    mul_nonneg (show 0 ≤ ⟪p,b r⟫ by rw [real_inner_comm]; exact hb.mem r) (hv r))).mp hu
  intro l hl
  exact (mul_eq_zero.mp (hh l (Finset.mem_univ _))).resolve_left
    (by rw [real_inner_comm]; exact (hb.2 l hl).ne')

theorem noTwoEdges (ha : EdgeAt a p i) (hb : EdgeAt b p j) (hc : p ∈ Closed c)
    (hab : Disjoint (Strict a) (Strict b)) (hac : Disjoint (Strict a) (Strict c))
    (hbc : Disjoint (Strict b) (Strict c)) : False := by
  have he := twoEdges ha hb hab
  have x := ha.opposite hc hac
  have y := hb.opposite hc hbc
  rw [he] at x
  have h := acute x y
  rw [inner_neg_right,real_inner_self_eq_norm_sq,b.norm_eq_one] at h
  norm_num at h

theorem vertex_force (hu : ‖p‖ = 1) (ha : p ∈ Closed a) (hb : p ∈ Closed b)
    (hc : p ∈ Closed c) (hab : Disjoint (Strict a) (Strict b))
    (hac : Disjoint (Strict a) (Strict c)) (hbc : Disjoint (Strict b) (Strict c)) :
    Vertex a p ∨ Vertex b p := by
  have sa : p ∉ Strict a := fun h => Set.disjoint_left.mp (mixed hab) h hb
  have sb : p ∉ Strict b := fun h => Set.disjoint_left.mp (mixed hab.symm) h ha
  rcases boundary_kind ha hu sa with e|⟨i,hi⟩
  · exact Or.inl e
  rcases boundary_kind hb hu sb with e|⟨j,hj⟩
  · exact Or.inr e
  exact (noTwoEdges hi hj hc hab hac hbc).elim

theorem pair_vertices (hu : ‖p‖ = 1) (ha : p ∈ Closed a) (hb : p ∈ Closed b)
    (hc : p ∈ Closed c) (hab : Disjoint (Strict a) (Strict b))
    (hac : Disjoint (Strict a) (Strict c)) (hbc : Disjoint (Strict b) (Strict c)) :
    (Vertex a p ∧ Vertex b p) ∨ (Vertex a p ∧ Vertex c p) ∨
      (Vertex b p ∧ Vertex c p) := by
  have ab := vertex_force hu ha hb hc hab hac hbc
  have bc := vertex_force hu hb hc ha hbc hab.symm hac.symm
  have ac := vertex_force hu ha hc hb hac hab hbc.symm
  tauto

theorem unique_intersection (hu : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (ha : p ∈ Closed a) (hb : p ∈ Closed b) (hc : p ∈ Closed c)
    (xa : x ∈ Closed a) (xb : x ∈ Closed b) (xc : x ∈ Closed c)
    (hab : Disjoint (Strict a) (Strict b))
    (hac : Disjoint (Strict a) (Strict c)) (hbc : Disjoint (Strict b) (Strict c)) : p = x := by
  let r := ‖p+x‖⁻¹
  have nn : p+x ≠ 0 := by
    intro e
    have h := acute ha xa
    have h' := congrArg (fun z => ⟪p,z⟫) e
    simp only [inner_add_right,inner_zero_right,real_inner_self_eq_norm_sq,hu] at h'
    linarith
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr nn)
  have eq : ‖r • (p+x)‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr nn)
  have inSet (e : Frame) (h : p ∈ Closed e) (k : x ∈ Closed e) : r • (p+x) ∈ Closed e := by
    intro l
    rw [real_inner_smul_right,inner_add_right]
    exact mul_nonneg hr.le (add_nonneg (h _) (k _))
  have eqv (e : Frame) (h : p ∈ Closed e) (k : x ∈ Closed e)
      (v : Vertex e (r • (p+x))) : p = x := by
    obtain ⟨m,hm⟩ := v
    have hz (l) (hl : l ≠ m) : ⟪e l,p⟫ = 0 ∧ ⟪e l,x⟫ = 0 := by
      have t := e.inner_eq_ite l m
      rw [hm,real_inner_smul_right,inner_add_right,if_neg hl] at t
      have tt := (mul_eq_zero.mp t).resolve_left hr.ne'
      constructor <;> linarith [h l,k l]
    exact (unit_of_support h hu m (fun l hl => (hz l hl).1)).symm.trans
      (unit_of_support k hx m (fun l hl => (hz l hl).2))
  exact (vertex_force eq (inSet a ha xa) (inSet b hb xb) (inSet c hc xc) hab hac hbc).elim
    (eqv a ha xa) (eqv b hb xb)

theorem unique_hemisphere (hu : ‖p‖ = 1)
    (ha : ∀ y ∈ Closed a, 0 ≤ ⟪p,y⟫) (hb : ∀ y ∈ Closed b, 0 ≤ ⟪p,y⟫)
    (hc : ∀ y ∈ Closed c, 0 ≤ ⟪p,y⟫)
    (hab : Disjoint (Strict a) (Strict b))
    (hac : Disjoint (Strict a) (Strict c)) (hbc : Disjoint (Strict b) (Strict c)) :
    ∀ z : V, ‖z‖ = 1 → (∀ y ∈ Closed a, 0 ≤ ⟪z,y⟫) →
    (∀ y ∈ Closed b, 0 ≤ ⟪z,y⟫) → (∀ y ∈ Closed c, 0 ≤ ⟪z,y⟫) → p = z :=
  fun _ hz za zb zc => unique_intersection hu hz ((hemisphere _ _).mp ha)
    ((hemisphere _ _).mp hb) ((hemisphere _ _).mp hc) ((hemisphere _ _).mp za)
    ((hemisphere _ _).mp zb) ((hemisphere _ _).mp zc) hab hac hbc

end Seven
