import Seven.Unified
noncomputable section
namespace Seven.Eight
open Matrix
theorem check_topology :
    (inferInstance : TopologicalSpace Moduli) =
    TopologicalSpace.coinduced orbit
      (TopologicalSpace.induced (fun x : Optimal => x.val)
        (inferInstance : TopologicalSpace Points)) := rfl

theorem check_relation (X Y : Optimal) : orbit X = orbit Y ↔
    ∃ (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (σ : Equiv.Perm (Fin 7))
      (τ : Fin 7 → Equiv.Perm (Fin 3)),
      ∀ n j, U.val *ᵥ (X.val n j).ofLp = (Y.val (σ n) (τ n j)).ofLp := orbit_exact _ _

theorem check_together (X : Optimal) (q : S) (l : Four) (f : Full X.val q l) :
    ∃ (G : ℝ → N → Frame) (R : ℝ → N → SO3),
      pts (G 0) = X.val ∧ Continuous (fun t => pts (G t)) ∧
      (∀ t o, pts (G t) (l o) = X.val (l o)) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, Arrangement (pts (G t)) (sSup Angles) ∧
        Full (pts (G t)) q l ∧ Opposite (pts (G t)) q l) ∧
      Deleted (G 1) ∧ Clock G q.val l ∧ Rotates G l R ∧
      (∀ W, Rotates G l W → W = R) ∧
      (∀ t ∈ Set.Icc (turnStart (G 0) q.val l) 1, ∀ n m,
        n ∉ Set.range l → m ∉ Set.range l →
        (R t n).val * (R (turnStart (G 0) q.val l) n).valᵀ =
        (R t m).val * (R (turnStart (G 0) q.val l) m).valᵀ) ∧
      ∃ γ : unitInterval → Optimal, Continuous γ ∧ γ 0 = X ∧
        (∀ t, (γ t).val = pts (G t.val)) ∧ Octahedral (γ 1).val ∧
        Continuous (fun t => orbit (γ t)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,u,_,_,a,_⟩ := unified_result
  obtain ⟨G,R,e,d,n,k,b,c,h,s⟩ := a X.val X.property q l f
  let γ : unitInterval → Optimal := fun t => ⟨pts (G t.val),(k _ t.property).1⟩
  have v : Continuous γ := (d.comp continuous_subtype_val).subtype_mk _
  exact ⟨G,R,e,d,n,k,b,c,h,fun W w => u G l W R w h,s,
    γ,v,Subtype.ext e,fun _ => rfl,⟨G 1,rfl,b⟩,orbit_continuous.comp v⟩

#print axioms check_topology
#print axioms check_relation
#print axioms check_together
end Seven.Eight
