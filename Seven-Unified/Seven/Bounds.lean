import Seven.Triangles

noncomputable section
open RealInnerProductSpace
namespace Seven

def Incidence (b : N → Frame) : Prop :=
  ∃ (p : V) (i j k : N), i ≠ j ∧ Vertex (b i) p ∧ Vertex (b j) p ∧ Vertex (b k) (-p)

def IncidenceLemma : Prop := ∀ b, Packing b → Incidence b

def Achievable (θ : ℝ) : Prop :=
  ∃ (v : N → I → V) (q : ℝ), TriPack v q ∧ Angle q = θ

theorem octant_triangles (b : N → Frame) (h : Packing b) :
    TriPack (fun i => ⇑(b i)) 0 := by
  refine ⟨fun i => ⟨(b i).orthonormal.linearIndependent, (b i).inner_eq_ite⟩, ?_⟩
  intro i j hij
  rw [inside_frame, inside_frame]
  exact h hij

theorem coordinate_packing : ∃ b : N → Frame, Packing b := by
  obtain ⟨f⟩ : Nonempty (N ↪ (I → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simp [I, N])
  let e := EuclideanSpace.basisFun I ℝ
  let v (i : N) (k : I) := if f i k then e k else -e k
  have hv (i : N) : Orthonormal ℝ (v i) := by
    apply orthonormal_iff_ite.mpr
    intro j k
    by_cases h : j = k
    · subst k
      unfold v
      split <;> simp [e.norm_eq_one]
    · unfold v
      cases hj : f i j <;> cases hk : f i k <;> simp [h] <;>
        exact (e.inner_eq_ite j k).trans (if_neg h)
  choose b hb using fun i => frame_of (hv i)
  refine ⟨b, ?_⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hij
  apply f.injective
  funext k
  have hi := hx k
  have hj := hy k
  rw [hb] at hi hj
  unfold v at hi hj
  cases ei : f i k <;> cases ej : f j k <;>
    simp [ei, ej] at hi hj ⊢ <;> linarith

theorem right_attained : Achievable (Real.pi/2) := by
  obtain ⟨b,hb⟩ := coordinate_packing
  exact ⟨_, _, octant_triangles b hb, by simp [Angle]⟩

theorem strict_reduction {v : N → I → V} {q : ℝ} (h : TriPack v q) (hq : q < 0) :
    ∃ b : N → Frame, Packing b ∧ ∀ ⦃i j⦄, i ≠ j →
      ∀ x ∈ Closed (b i), x ∈ Closed (b j) → x = 0 := by
  choose b hb using fun i => (h.1 i).inscribed hq
  have hd : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ Closed (b i), x ∈ Closed (b j) → x = 0 := by
    intro i j hij x hx hy
    by_contra hn
    exact Set.disjoint_left.mp (h.2 hij) (hb i x hx hn) (hb j x hy hn)
  refine ⟨b, ?_, hd⟩
  intro i j hij
  exact Set.disjoint_left.mpr (fun x hx hy =>
    strict_ne hx (hd hij x (strict_closed hx) (strict_closed hy)))

theorem upper_of_incidence (key : IncidenceLemma) {θ : ℝ} (h : Achievable θ) :
    θ ≤ Real.pi/2 := by
  obtain ⟨v,q,hv,rfl⟩ := h
  by_contra! ht
  obtain ⟨b,hb,hd⟩ := strict_reduction hv ((hv.1 0).obtuse.mp ht)
  obtain ⟨p,i,j,_,hij,⟨k,rfl⟩,⟨l,hl⟩,_⟩ := key b hb
  have h0 := hd hij _ (vertex_closed _ k) (hl ▸ vertex_closed _ l)
  simpa [(b i).norm_eq_one] using congrArg norm h0

theorem maximum_of_incidence (key : IncidenceLemma) :
    IsGreatest {θ | Achievable θ} (Real.pi / 2) :=
  ⟨right_attained, fun _ h => upper_of_incidence key h⟩

theorem supremum_of_incidence (key : IncidenceLemma) :
    sSup {θ | Achievable θ} = Real.pi / 2 :=
  (maximum_of_incidence key).csSup_eq

theorem equality_frames {v : N → I → V} {q : ℝ} (h : TriPack v q)
    (he : Angle q = Real.pi / 2) : ∃ b : N → Frame, Packing b ∧ ∀ i, ⇑(b i) = v i := by
  obtain rfl := (h.1 0).right.mp he
  choose b hb using fun i => (h.1 i).rightFrame
  refine ⟨b, ?_, hb⟩
  intro i j hij
  rw [← inside_frame, ← inside_frame, hb, hb]
  exact h.2 hij

end Seven
