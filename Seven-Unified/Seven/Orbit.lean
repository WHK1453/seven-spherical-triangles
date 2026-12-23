import Seven.Complete
noncomputable section
open RealInnerProductSpace Matrix
namespace Seven.Eight

abbrev Optimal := {X : Points // Arrangement X (sSup Angles)}

def Congruent (X Y : Points) : Prop :=
  ∃ (U : SO3) (σ : Equiv.Perm N) (τ : N → Equiv.Perm I),
    ∀ n j, U.val *ᵥ (X n j).ofLp = (Y (σ n) (τ n j)).ofLp

theorem congr_refl (X : Points) : Congruent X X :=
  ⟨1,Equiv.refl _,fun _ => Equiv.refl _,fun _ _ => one_mulVec _⟩

theorem congr_symm {X Y : Points} (h : Congruent X Y) : Congruent Y X := by
  obtain ⟨U,σ,τ,e⟩ := h
  refine ⟨U⁻¹,σ.symm,fun n => (τ (σ.symm n)).symm,fun n j => ?_⟩
  have k := e (σ.symm n) ((τ (σ.symm n)).symm j)
  rw [σ.apply_symm_apply,Equiv.apply_symm_apply] at k
  rw [← k,mulVec_mulVec,show (U⁻¹).val * U.val = 1 from
    congrArg (fun u : SO3 => u.val) (inv_mul_cancel U),one_mulVec]

theorem congr_trans {X Y Z : Points} (h : Congruent X Y) (g : Congruent Y Z) :
    Congruent X Z := by
  obtain ⟨U,σ,τ,e⟩ := h
  obtain ⟨W,a,b,k⟩ := g
  refine ⟨W*U,σ.trans a,fun n => (τ n).trans (b (σ n)),fun n j => ?_⟩
  change (W.val * U.val) *ᵥ _ = _
  rw [← mulVec_mulVec,e]
  exact k _ _

def orbitSetoid : Setoid Optimal where
  r x y := Congruent x.val y.val
  iseqv := ⟨fun _ => congr_refl _,fun h => congr_symm h,fun h k => congr_trans h k⟩

abbrev Moduli := Quotient orbitSetoid

def orbit (X : Optimal) : Moduli := Quotient.mk orbitSetoid X

theorem orbit_exact (X Y : Optimal) : orbit X = orbit Y ↔ Congruent X.val Y.val :=
  ⟨Quotient.exact,fun h => @Quotient.sound Optimal orbitSetoid X Y h⟩

theorem orbit_continuous : Continuous orbit := continuous_quotient_mk'

theorem match_frame (d e : Frame) :
    ∃ (U : SO3) (σ : Equiv.Perm I), ∀ j, U.val *ᵥ (d j).ofLp = (e (σ j)).ofLp := by
  have h := congrArg Matrix.det (rot_orth d e)
  rw [det_mul,det_transpose,det_one] at h
  by_cases a : (rot d e).det = 1
  · exact ⟨⟨_,mem_specialOrthogonalGroup_iff.mpr
      ⟨(mem_orthogonalGroup_iff I ℝ).mpr (rot_orth d e),a⟩⟩,Equiv.refl _,rot_vertex d e⟩
  have m : (rot d e).det = -1 := by
    rcases mul_eq_zero.mp (show ((rot d e).det-1)*((rot d e).det+1) = 0 by nlinarith) with k|k
    · exact (a (by linarith)).elim
    · linarith
  let σ : Equiv.Perm I := Equiv.swap 0 1
  let b := e.reindex σ.symm
  have col : cols b = (cols e).submatrix id σ := by
    ext i j
    change b j i = e (σ j) i
    simp [b,OrthonormalBasis.reindex_apply]
  have sn : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap (by decide : (0 : I) ≠ 1)
  have db : (rot d b).det = 1 := by
    rw [rot,det_mul,col,det_permute',sn]
    rw [rot,det_mul,det_transpose] at m
    norm_num
    linarith
  refine ⟨⟨_,mem_specialOrthogonalGroup_iff.mpr
    ⟨(mem_orthogonalGroup_iff I ℝ).mpr (rot_orth d b),db⟩⟩,σ,fun j => ?_⟩
  change rot d b *ᵥ _ = _
  rw [rot_vertex]
  simp [b,OrthonormalBasis.reindex_apply]

end Seven.Eight
