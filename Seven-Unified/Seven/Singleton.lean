import Seven.Contact

noncomputable section
open RealInnerProductSpace
namespace Seven
variable {a b c d : Frame} {x y : V} {i j : I}

theorem no_inside (hx : x ∈ Closed a) (hy : y ∈ Closed a)
    (hxb : x ∈ Closed b) (hyb : y ∈ Closed b)
    (nx : x ≠ 0) (ny : y ≠ 0) (hxy : ⟪x,y⟫ = 0) (k : I) : a k ∉ Strict b := by
  intro hi
  rw [← a.sum_inner_mul_inner] at hxy
  refine (ne_of_gt ?_ : ∑ i, ⟪x,a i⟫*⟪a i,y⟫ ≠ 0) hxy
  apply Finset.sum_pos' (fun i _ => mul_nonneg (by rw [real_inner_comm]; exact hx i) (hy i))
  exact ⟨k, Finset.mem_univ _, mul_pos (by rw [real_inner_comm]; exact veryAcute hi hxb nx)
    (veryAcute hi hyb ny)⟩

theorem PointOnly.cross (h : PointOnly a b x) (e : EdgeAt b x i)
    (hxb : x ∈ Closed c) (hc : Disjoint (Strict b) (Strict c)) : Special a c := by
  have hy := e.opposite hxb hc
  obtain ⟨ha,hs⟩ := h.implications e
  have nx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unit]; norm_num)
  have ny : -b i ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_neg,b.norm_eq_one]; norm_num)
  have hz : ⟪x,-b i⟫ = 0 := by rw [inner_neg_right,real_inner_comm,e.1,neg_zero]
  refine ⟨?_,no_inside h.left ha hxb hy nx ny hz,no_inside hxb hy h.left ha nx ny hz⟩
  by_contra! hn
  have hd : Disjoint (Strict a) (Strict c) := Set.disjoint_left.mpr hn
  exact Set.disjoint_left.mp (mixed hd) hs
    (fun k => by rw [inner_add_right]; exact add_nonneg (hxb k) (hy k))

theorem PointOnly.no_special (h : PointOnly a b x) : ¬ Special a b := by
  intro hs
  obtain ⟨w,hw,hw'⟩ := hs.overlap
  obtain ⟨t,ht⟩ := h.ray _ (strict_closed hw) (strict_closed hw')
  obtain ⟨j,hj⟩ : ∃ j, ⟪a j,x⟫ ≤ 0 :=
    not_forall.mp h.boundary |>.imp (fun _ h' => le_of_not_gt h')
  have h0 := hw j
  rw [← ht, real_inner_smul_right, le_antisymm hj (h.left j),mul_zero] at h0
  exact lt_irrefl _ h0

theorem PointOnly.one_edge (h : PointOnly a b x) (k : PointOnly a c x)
    (eb : EdgeAt b x i) (ec : EdgeAt c x j)
    (hbc : Disjoint (Strict b) (Strict c)) : False := by
  have u := eb.opposite k.right hbc
  have hu : ⟪x,-b i⟫ = 0 := by rw [inner_neg_right,real_inner_comm,eb.1,neg_zero]
  have t : -b i = c j := by
    symm
    apply unit_of_support u (by rw [norm_neg,b.norm_eq_one])
    intro l hl
    rw [← c.sum_inner_mul_inner] at hu
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
      mul_nonneg (show 0 ≤ ⟪x,c r⟫ by rw [real_inner_comm]; exact k.right r) (u r))).mp hu
    exact (mul_eq_zero.mp (hh l (Finset.mem_univ _))).resolve_left
      (by rw [real_inner_comm]; exact (ec.2 l hl).ne')
  have hm := acute (h.implications eb).1 (k.implications ec).1
  rw [t,inner_neg_right,real_inner_self_eq_norm_sq,c.norm_eq_one] at hm
  norm_num at hm

theorem PointOnly.one_vertex (h : PointOnly a b x) (k : PointOnly c b x)
    (e : EdgeAt b x i) (hac : Disjoint (Strict a) (Strict c)) : False :=
  Set.disjoint_left.mp hac (h.implications e).2 (k.implications e).2

def SameOrApart (a b : Frame) := a = b ∨ Disjoint (Strict a) (Strict b)

theorem PointOnly.shared (h : PointOnly a b x) (k : PointOnly c d x)
    (ac : SameOrApart a c) (bd : SameOrApart b d)
    (unique : Vertex a x → Vertex b x → Vertex c x → Vertex d x → a = c) :
    a = c ∨ b = d ∨ Special a d ∨ Special c b := by
  rcases ac with e | ac
  · exact Or.inl e
  rcases bd with e | bd
  · exact Or.inr (Or.inl e)
  rcases boundary_kind h.left h.unit h.boundary with ha|⟨i,hi⟩
  · rcases boundary_kind h.right h.unit h.symm.boundary with hb|⟨i,hi⟩
    · rcases boundary_kind k.left k.unit k.boundary with hc|⟨j,hj⟩
      · rcases boundary_kind k.right k.unit k.symm.boundary with hd|⟨j,hj⟩
        · exact Or.inl (unique ha hb hc hd)
        · exact Or.inr (Or.inr (Or.inr (k.cross hj h.right bd.symm)))
      · exact Or.inr (Or.inr (Or.inl (k.symm.cross hj h.left ac.symm).symm))
    · exact Or.inr (Or.inr (Or.inl (h.cross hi k.right bd)))
  · exact Or.inr (Or.inr (Or.inr (h.symm.cross hi k.left ac).symm))

end Seven
