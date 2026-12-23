import Seven.Charts
import Seven.Reduction
import Seven.Sphere
import Seven.Longitude
import Seven.Obstruction

noncomputable section
open RealInnerProductSpace
namespace Seven

def tangent (x y : V) := y - ⟪x,y⟫ • x

def Arrangement (v : N → I → V) (θ : ℝ) : Prop :=
  (∀ i, LinearIndependent ℝ (v i)) ∧
  (∀ i j, ‖v i j‖ = 1) ∧
  (∃ d : ℝ, ∀ i j k, j ≠ k → InnerProductGeometry.angle (v i j) (v i k) = d) ∧
  (∀ ⦃i j⦄, i ≠ j → Disjoint (interior (Triangle (v i))) (interior (Triangle (v j)))) ∧
  (∀ i j k l, j ≠ k → j ≠ l → k ≠ l →
    InnerProductGeometry.angle (tangent (v i j) (v i k)) (tangent (v i j) (v i l)) = θ)

def Angles : Set ℝ := {θ | ∃ v, Arrangement v θ}

theorem arrangement_iff {v : N → I → V} {θ : ℝ} :
    Arrangement v θ ↔ ∃ q, TriPack v q ∧ Angle q = θ := by
  have tangent_eq {q : ℝ} (h : TriPack v q) (i : N) (j k l : I)
      (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
      InnerProductGeometry.angle (tangent (v i j) (v i k)) (tangent (v i j) (v i l)) =
        Angle q := by
    simp only [tangent,(h.1 i).gram,jk,jl,if_false]
    exact (h.1 i).angle j k l jk jl kl
  constructor
  · rintro ⟨hi,hu,⟨d,hd⟩,hp,ht⟩
    have hs : SphericalPack v (Real.cos d) := by
      refine ⟨fun i => ⟨hi i,fun j k => ?_⟩,hp⟩
      by_cases he : j = k
      · subst k
        simp [hu]
      · rw [if_neg he, ← hd i j k he,InnerProductGeometry.cos_angle,hu,hu,mul_one,div_one]
    have h := spherical_iff.mp hs
    exact ⟨_,h,(tangent_eq h 0 0 1 2 (by decide) (by decide) (by decide)).symm.trans
      (ht 0 0 1 2 (by decide) (by decide) (by decide))⟩
  · rintro ⟨q,h,rfl⟩
    have hu (i : N) (j : I) : ‖v i j‖ = 1 := by
      rw [norm_eq_sqrt_real_inner,(h.1 i).gram,if_pos rfl,Real.sqrt_one]
    refine ⟨fun i => (h.1 i).independent,hu,⟨Real.arccos q,?_⟩,
      (spherical_iff.mpr h).2,tangent_eq h⟩
    intro i j k hj
    simp [InnerProductGeometry.angle,hu,(h.1 i).gram,hj]

theorem angles_eq : Angles = {θ | Achievable θ} := by
  ext θ
  simp only [Angles,Set.mem_setOf_eq,arrangement_iff,Achievable]

theorem lower_bound : Real.pi / 2 ∈ Angles := by
  rw [angles_eq]
  exact right_attained

def MainTheorem : Prop :=
  sSup Angles = Real.pi / 2 ∧ Real.pi / 2 ∈ Angles ∧
    ∀ v, Arrangement v (sSup Angles) → SphericalTiles v

theorem first_of_grid (g : GridObstruction) : sSup Angles = Real.pi / 2 := by
  rw [angles_eq]
  exact (optimal_angle_of_grid g).csSup_eq

theorem main_of_grid_and_charts (g : GridObstruction) (r : ChartRealization) :
    MainTheorem := by
  have he := first_of_grid g
  refine ⟨he,lower_bound,fun v h => ?_⟩
  obtain ⟨q,hq,ha⟩ := arrangement_iff.mp h
  obtain ⟨F,hf,ht⟩ := equality_of_grid_and_charts g r hq (ha.trans he)
  rw [← (show (fun i => ⇑(F i)) = v from funext hf)]
  exact to_sphere ht

theorem optimal_angle : sSup Angles = Real.pi / 2 := first_of_grid no_grid

theorem optimal_attained : IsGreatest Angles (Real.pi / 2) := by
  rw [angles_eq]
  exact optimal_angle_of_grid no_grid

theorem main_of_charts (r : ChartRealization) : MainTheorem := main_of_grid_and_charts no_grid r

theorem hass_schlafly_5_12 : MainTheorem := main_of_charts chart_realization

theorem optimal_structure (v : N → I → V) (h : Arrangement v (Real.pi / 2)) :
    SphericalTiles v := hass_schlafly_5_12.2.2 v (by rwa [optimal_angle])

end Seven
