import Seven.OctaOrbit
noncomputable section
namespace Seven.Eight

theorem to_deleted (X : Optimal) :
    ∃ Y : Optimal, Octahedral Y.val ∧ Joined (orbit X) (orbit Y) := by
  obtain ⟨q,l,f⟩ := (section_eight.1 X.val X.property).1
  obtain ⟨G,_,e,h,_,k,d,_⟩ := timed_motion X.property f
  let γ : unitInterval → Optimal := fun t => ⟨pts (G t.val),(k _ t.property).1⟩
  have c : Continuous γ := (h.comp continuous_subtype_val).subtype_mk _
  have a : γ 0 = X := Subtype.ext e
  refine ⟨γ 1,⟨G 1,rfl,d⟩,⟨⟨⟨fun t => orbit (γ t),orbit_continuous.comp c⟩,?_,rfl⟩⟩⟩
  exact congrArg orbit a

theorem moduli_path_connected : PathConnectedSpace Moduli := by
  obtain ⟨X,h,_⟩ := section_eight.2
  refine ⟨⟨orbit ⟨X,h⟩⟩,?_⟩
  intro x y
  induction x using Quotient.inductionOn with
  | _ A =>
    induction y using Quotient.inductionOn with
    | _ B =>
      obtain ⟨U,⟨F,u,a⟩,g⟩ := to_deleted A
      obtain ⟨W,⟨G,w,b⟩,k⟩ := to_deleted B
      have e : orbit U = orbit W := (orbit_exact U W).mpr (by
        rw [← u,← w];exact deleted_congruent a b)
      rw [e] at g
      exact g.trans k.symm

end Seven.Eight
