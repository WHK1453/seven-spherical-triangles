import Seven.Matching

noncomputable section
open RealInnerProductSpace
namespace Seven

def EdgeAt (b : Frame) (x : V) (i : I) :=
  ⟪b i,x⟫ = 0 ∧ ∀ j, j ≠ i → 0 < ⟪b j,x⟫

structure PointOnly (a b : Frame) (x : V) : Prop where
  unit : ‖x‖ = 1
  left : x ∈ Closed a
  right : x ∈ Closed b
  ray : ∀ y ∈ Closed a, y ∈ Closed b → ∃ t : ℝ, t • x = y

variable {a b c d : Frame} {x n : V} {i : I}

theorem PointOnly.symm (h : PointOnly a b x) : PointOnly b a x :=
  ⟨h.unit,h.right,h.left,fun y hy hz => h.ray y hz hy⟩

theorem EdgeAt.mem (h : EdgeAt b x i) : x ∈ Closed b := by
  intro j
  by_cases e : j = i
  · subst j; exact h.1.ge
  exact (h.2 j e).le

theorem EdgeAt.step (h : EdgeAt b x i) (hy : 0 ≤ ⟪b i,n⟫) :
    ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), x + t • n ∈ Closed b := by
  apply Filter.eventually_all.mpr
  intro j
  by_cases e : j = i
  · subst j
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [inner_add_right,real_inner_smul_right,h.1,zero_add]
    exact mul_nonneg (le_of_lt ht) hy
  · have hc : Continuous (fun t : ℝ => ⟪b j, x + t • n⟫) :=
      continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
    filter_upwards [(hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
      (lt_mem_nhds (show 0 < ⟪b j,x + (0:ℝ) • n⟫ by simpa using h.2 j e))] with t ht
    exact le_of_lt ht

theorem unit_of_support (hx : x ∈ Closed a) (hu : ‖x‖ = 1)
    (k : I) (h : ∀ j, j ≠ k → ⟪a j,x⟫ = 0) : a k = x := by
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  obtain ⟨hp,he⟩ := single_support hx hn k h
  have he' := congrArg norm he
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,a.norm_eq_one,mul_one,hu] at he'
  rwa [he',one_smul] at he

theorem PointOnly.boundary (h : PointOnly a b x) : x ∉ Strict a := by
  intro hx
  have he : ∀ j, ⟪b j,x⟫ ≠ 0 := by
    intro j hj
    have hc : Continuous (fun t : ℝ => x + t • b j) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ha := (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
      ((strict_open a).eventually_mem (by simpa using hx : x + (0:ℝ) • b j ∈ Strict a))
    obtain ⟨t,ht,hu⟩ := (ha.and (Filter.eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    have hp : 0 < t := hu
    obtain ⟨s,hs⟩ := h.ray _ (strict_closed ht) (by
      intro k
      rw [inner_add_right,real_inner_smul_right]
      exact add_nonneg (h.right k) (mul_nonneg hp.le (vertex_closed b j k)))
    have e := congrArg (fun w => ⟪b j,w⟫) hs
    simp only [real_inner_smul_right,inner_add_right,b.inner_eq_ite,if_true,hj] at e
    linarith
  have hb : x ∈ Strict b := fun j => lt_of_le_of_ne (h.right j) (Ne.symm (he j))
  have hc : Continuous (fun t : ℝ => x + t • b 0) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hs := (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
    (((strict_open a).inter (strict_open b)).eventually_mem (by
      simpa using And.intro hx hb : x + (0:ℝ) • b 0 ∈ Strict a ∩ Strict b))
  obtain ⟨t,⟨ht,ht'⟩,hu⟩ := (hs.and (Filter.eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have hp : 0 < t := hu
  obtain ⟨s,hs⟩ := h.ray _ (strict_closed ht) (strict_closed ht')
  have eq (j : I) := congrArg (fun w => ⟪b j,w⟫) hs
  have h1 := eq 1
  have h0 := eq 0
  simp only [real_inner_smul_right,inner_add_right,b.inner_eq_ite,if_true,
    if_neg (show (1:I) ≠ 0 by decide),mul_zero,add_zero] at h1 h0
  have h2 : s = 1 := mul_right_cancel₀ (he 1) (h1.trans (one_mul _).symm)
  rw [h2] at h0
  linarith

theorem boundary_kind (hx : x ∈ Closed a) (hu : ‖x‖ = 1) (hs : x ∉ Strict a) :
    Vertex a x ∨ ∃ i, EdgeAt a x i := by
  change ¬ ∀ i, 0 < ⟪a i,x⟫ at hs
  obtain ⟨i,hi⟩ := not_forall.mp hs
  have ei := le_antisymm (le_of_not_gt hi) (hx i)
  by_cases he : ∀ j, j ≠ i → 0 < ⟪a j,x⟫
  · exact Or.inr ⟨i,ei,he⟩
  push Not at he
  obtain ⟨j,ji,hj⟩ := he
  have ex : ∀ i j : I, ∃ k : I, ∀ l, l ≠ k → i ≠ j → l = i ∨ l = j := by decide
  obtain ⟨k,hk⟩ := ex i j
  refine Or.inl ⟨k,unit_of_support hx hu k (fun l hl => ?_)⟩
  rcases hk l hl ji.symm with rfl|rfl
  · exact ei
  · exact le_antisymm hj (hx _)

theorem PointOnly.edge_inward (h : PointOnly a b x) (e : EdgeAt b x i) :
    ∀ j, ⟪b i,a j⟫ < 0 ∨ a j = x := by
  intro j
  by_cases hneg : ⟪b i,a j⟫ < 0
  · exact Or.inl hneg
  right
  obtain ⟨t,ht,hu⟩ := ((e.step (le_of_not_gt hneg)).and
    (Filter.eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have hp : 0 < t := hu
  obtain ⟨s,hs⟩ := h.ray _ (by
    intro k
    rw [inner_add_right,real_inner_smul_right]
    exact add_nonneg (h.left k) (mul_nonneg hp.le (vertex_closed a j k))) ht
  have hst : s ≠ 1 := by
    rintro rfl
    rw [one_smul] at hs
    have e0 : t • a j = 0 := add_left_cancel (hs.symm.trans (add_zero x).symm)
    exact (smul_ne_zero hp.ne' (norm_ne_zero_iff.mp (by rw [a.norm_eq_one]; norm_num))) e0
  have h0 (k) (hk : k ≠ j) : ⟪a k,x⟫ = 0 := by
    have hj := congrArg (fun w => ⟪a k,w⟫) hs
    simp only [inner_add_right, real_inner_smul_right,a.inner_eq_ite,if_neg hk,
      mul_zero,add_zero] at hj
    by_contra hne
    exact hst (mul_right_cancel₀ hne (hj.trans (one_mul _).symm))
  exact unit_of_support h.left h.unit j h0

theorem PointOnly.vertex (h : PointOnly a b x) (e : EdgeAt b x i) : Vertex a x := by
  by_contra hv
  have hz : ⟪-b i,x⟫ = 0 := by rw [inner_neg_left,e.1,neg_zero]
  have hs : -b i ∈ Strict a := by
    intro j
    rw [inner_neg_right,real_inner_comm]
    exact neg_pos.mpr ((h.edge_inward e j).resolve_right fun hh => hv ⟨j,hh⟩)
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unit]; norm_num)
  exact (veryAcute hs h.left hn).ne' hz

theorem PointOnly.implications (h : PointOnly a b x) (e : EdgeAt b x i) :
    -b i ∈ Closed a ∧ x + -b i ∈ Strict a := by
  constructor
  · intro j
    rw [inner_neg_right,real_inner_comm]
    rcases h.edge_inward e j with h1|h1
    · exact neg_nonneg.mpr h1.le
    · rw [h1,e.1,neg_zero]
  · intro j
    rw [inner_add_right,inner_neg_right,real_inner_comm (b i) (a j)]
    rcases h.edge_inward e j with h1|h1
    · linarith [h.left j]
    · rw [h1,e.1,real_inner_self_eq_norm_sq,h.unit]
      norm_num

theorem EdgeAt.opposite (e : EdgeAt b x i) (hx : x ∈ Closed c)
    (h : Disjoint (Strict b) (Strict c)) : -b i ∈ Closed c := by
  obtain ⟨m,hm,hb,hc⟩ := antipodal h
  have hz := acute hx hc
  rw [inner_neg_right, ← b.sum_inner_mul_inner] at hz
  have hs : ∑ j, ⟪x,b j⟫*⟪b j,m⟫ = 0 :=
    le_antisymm (by linarith) (by rw [b.sum_inner_mul_inner]; exact acute e.mem hb)
  have eq := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (show 0 ≤ ⟪x,b j⟫ by rw [real_inner_comm]; exact e.mem j)
      (hb j))).mp hs
  obtain ⟨hp,he⟩ := single_support hb hm i (fun j hj =>
    (mul_eq_zero.mp (eq j (Finset.mem_univ _))).resolve_left
      (by rw [real_inner_comm]; exact (e.2 j hj).ne'))
  intro k
  have hk := hc k
  rw [← he, ← smul_neg, real_inner_smul_right] at hk
  exact nonneg_of_mul_nonneg_right hk hp

end Seven
