import Seven.General
noncomputable section
namespace Seven.Parity
abbrev W := Fin 4 → Set.Icc (0:ℝ) 1
def Safe (a b c d : V) := ∀ t : W, (t 0).val+(t 1).val+(t 2).val+(t 3).val = 1 →
  (t 0).val • a + (t 1).val • b ≠ (t 2).val • c + (t 3).val • d

theorem open_safe (a b c d : Node) : IsOpen {z : Space | Safe (z a) (z b) (z c) (z d)} := by
  let bad := {s : Space × W | (s.2 0).val+(s.2 1).val+(s.2 2).val+(s.2 3).val = 1 ∧
    (s.2 0).val • s.1 a + (s.2 1).val • s.1 b = (s.2 2).val • s.1 c + (s.2 3).val • s.1 d}
  have hc : IsClosed bad := by
    unfold bad
    rw [Set.setOf_and]
    apply IsClosed.inter <;> apply isClosed_eq <;> fun_prop
  have he : {z : Space | Safe (z a) (z b) (z c) (z d)} = (Prod.fst '' bad)ᶜ := by
    ext z
    simp [bad,Safe,Set.mem_image,not_exists]
  rw [he]
  exact (isClosedMap_fst_of_compactSpace bad hc).isOpen_compl

theorem Safe.apart {a b c d : V} (h : Safe a b c d) : Apart a b c d := by
  intro s t u v hs ht hu hv h1 h2 he
  let n := s+t+u+v
  have hn : 0 < n := by unfold n; linarith
  have f (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ n) : x/n ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hx hn.le, (div_le_iff₀ hn).mpr (by linarith)⟩
  let w : W := ![⟨_,f s hs (by unfold n;linarith)⟩,⟨_,f t ht (by unfold n;linarith)⟩,
    ⟨_,f u hu (by unfold n;linarith)⟩,⟨_,f v hv (by unfold n;linarith)⟩]
  apply h w
  · change s/n + t/n + u/n + v/n = 1
    rw [← add_div,← add_div,← add_div]
    exact div_self hn.ne'
  · change (s/n) • a + (t/n) • b = (u/n) • c + (v/n) • d
    simpa only [smul_add,smul_smul,div_eq_mul_inv,mul_comm _ n⁻¹] using
      congrArg (fun y : V => n⁻¹ • y) he
end Seven.Parity
