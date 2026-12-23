import Seven.Slice
noncomputable section
open Classical RealInnerProductSpace
namespace Seven.Trim
variable {a b : Frame} {x y w : V}

theorem Site.infinite (h : Site a b w x) (k : Site a b w y) (he : x ≠ y) :
    {z | Site a b w z}.Infinite := by
  have xx : ⟪x,x⟫ = 1 := by rw [real_inner_self_eq_norm_sq,h.unit,one_pow]
  have yy : ⟪y,y⟫ = 1 := by rw [real_inner_self_eq_norm_sq,k.unit,one_pow]
  have hyx : ⟪y,x⟫ = ⟪x,y⟫ := real_inner_comm _ _
  have hx := acute h.left k.left
  have p : 0 < 1 - ⟪x,y⟫^2 := by
    have g := real_inner_self_pos.mpr (sub_ne_zero.mpr he)
    rw [inner_sub_left,inner_sub_right,inner_sub_right,xx,yy,hyx] at g
    nlinarith
  let f (i : ℕ) := x + (i:ℝ) • y
  have v (i : ℕ) : ⟪x,f i⟫ = 1+i*⟪x,y⟫ := by rw [show f i = x + (i:ℝ) • y from rfl,
    inner_add_right,real_inner_smul_right,xx]
  have u (i : ℕ) : ⟪y,f i⟫ = ⟪x,y⟫+i := by
    unfold f; rw [inner_add_right,real_inner_smul_right,hyx,yy,mul_one]
  have n (i) : f i ≠ 0 := by
    intro hz
    have hv := v i
    rw [hz,inner_zero_right] at hv
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hx]
  let z (i : ℕ) := ‖f i‖⁻¹ • f i
  have inj : Function.Injective z := by
    intro i j e
    have vi := congrArg (fun b => ⟪x,b⟫) e
    have ui := congrArg (fun b => ⟪y,b⟫) e
    simp only [z,real_inner_smul_right,v,u] at vi ui
    have eq : ‖f i‖⁻¹ * ((i:ℝ)-j) * (1-⟪x,y⟫^2) = 0 := by
      linear_combination (1+(j:ℝ)*⟪x,y⟫)*ui - (⟪x,y⟫+(j:ℝ))*vi
    have e' := (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right p.ne')).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.mpr (n i)))
    exact_mod_cast sub_eq_zero.mp e'
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  have c (d : Frame) (s : x ∈ Closed d) (t : y ∈ Closed d) : f i ∈ Closed d := by
    intro j
    unfold f
    rw [inner_add_right,real_inner_smul_right]
    exact add_nonneg (s j) (mul_nonneg (by positivity) (t j))
  exact site (c _ h.left k.left) (c _ h.right k.right)
    (by unfold f;rw [inner_add_right,real_inner_smul_right,h.on,k.on,mul_zero,add_zero]) (n i)

theorem select {α : Type} [Fintype α] (P : α → V → Prop) (H : ∀ i, ∃ x, P i x)
    (inf : ∀ i x y, P i x → P i y → x ≠ y → {z | P i z}.Infinite) :
    ∃ f : α → V, (∀ i, P i (f i)) ∧ ∀ i j, i ≠ j → f i = f j → ∀ x, P i x → x = f i := by
  suffices ∀ s : Finset α, ∃ f : α → V, (∀ i, P i (f i)) ∧
      ∀ i ∈ s, ∀ j, i ≠ j → f i = f j → ∀ x, P i x → x = f i by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    choose f hf using H
    exact ⟨f,hf,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨f,hf,hg⟩ := ih
    by_cases t : ∀ x, P i x → x = f i
    · refine ⟨f,hf,?_⟩
      intro j hj l jl e
      rcases Finset.mem_insert.mp hj with rfl|hm
      · exact t
      exact hg j hm l jl e
    push Not at t
    obtain ⟨x,hx,he⟩ := t
    obtain ⟨y,hy,hn⟩ := (inf i x (f i) hx (hf i) he).exists_notMem_finite (Set.finite_range f)
    refine ⟨Function.update f i y,?_,?_⟩
    · intro j
      by_cases e : j = i
      · subst j; simpa using hy
      rw [Function.update_of_ne e]; exact hf j
    · intro j hj k jk e
      by_cases ji : j = i
      · subst j
        rw [Function.update_self,Function.update_of_ne jk.symm] at e
        exact (hn ⟨k,e.symm⟩).elim
      rw [Function.update_of_ne ji] at e ⊢
      by_cases ki : k = i
      · subst k
        rw [Function.update_self] at e
        exact (hn ⟨j,e⟩).elim
      rw [Function.update_of_ne ki] at e
      exact hg j ((Finset.mem_insert.mp hj).resolve_left ji) k jk e

end Seven.Trim
