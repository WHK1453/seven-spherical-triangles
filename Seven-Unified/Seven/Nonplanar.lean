import Seven.Rows
import Seven.Safe

noncomputable section
namespace Seven.Parity
open Node
theorem odd {p01 p02 p10 p12 p20 p21 q01 q02 q10 q12 q20 q21 s01 s02 s10 s12 s20 s21 k0 k1 k2 : Bool}
    (h01 : (p01 ^^ q01) = (s01 ^^ k0))
    (h02 : (p02 ^^ q02) = (s02 ^^ k0))
    (h10 : (p10 ^^ q10) = (s10 ^^ k1))
    (h12 : (p12 ^^ q12) = (s12 ^^ k1))
    (h20 : (p20 ^^ q20) = (s20 ^^ k2))
    (h21 : (p21 ^^ q21) = (s21 ^^ k2))
    (h : ((s01 ^^ s10) ^^ (s02 ^^ s20) ^^ (s12 ^^ s21)) = true) :
    (p01 ^^ p02 ^^ p10 ^^ p12 ^^ p20 ^^ p21) ≠ (q01 ^^ q02 ^^ q10 ^^ q12 ^^ q20 ^^ q21) := by
  intro e
  have hh : ((p01 ^^ q01) ^^ (p02 ^^ q02) ^^ (p10 ^^ q10) ^^ (p12 ^^ q12) ^^ (p20 ^^ q20) ^^ (p21 ^^ q21)) = false := by
    have f := congrArg (fun z => z ^^ (q01 ^^ q02 ^^ q10 ^^ q12 ^^ q20 ^^ q21)) e
    simp only [Bool.xor_self] at f
    simp only [Bool.xor_left_comm,Bool.xor_comm] at f ⊢
    exact f
  rw [h01,h02,h10,h12,h20,h21] at hh
  simp only [Bool.xor_left_comm,Bool.xor_comm,cancel] at hh h
  simp only [Bool.xor_self,Bool.xor_false] at hh
  exact Bool.false_ne_true (hh.symm.trans h)

variable {z : Space}

theorem GP.opposite (g : GP z) (i j l : I) (jl : j ≠ l) :
    (S z (R i) (B j) (B l) ^^ S z (R i) (B l) (B j)) =
      (sg (z Q) (z (R i)) (z (B j)) == sg (z Q) (z (R i)) (z (B l))) := by
  unfold S
  rw [rev (g Q (B j) (B l) (by simp) (by simp) (by simp [jl]))]
  exact pair _ _ _

theorem GP.oddRow (g : GP z) (i : I) : row (T z) i ≠ row (U z) i := by
  refine odd (g.bend i 0 1 (by decide))
    (g.bend i 0 2 (by decide))
    (g.bend i 1 0 (by decide))
    (g.bend i 1 2 (by decide))
    (g.bend i 2 0 (by decide))
    (g.bend i 2 1 (by decide)) ?_
  rw [g.opposite i 0 1 (by decide),g.opposite i 0 2 (by decide),g.opposite i 1 2 (by decide)]
  exact (show ∀ a b c : Bool, ((a == b) ^^ (a == c) ^^ (b == c)) = true by decide) _ _ _

theorem GP.impossible (g : GP z) (h : Drawing z) : False := by
  have e (i k : I) := @GP.rows z g h i k
  exact g.oddRow 1 ((e 1 2 (by decide)).trans ((e 0 2 (by decide)).symm.trans
    (e 0 1 (by decide))))

def Clean (z : Space) (i j k l : I) :=
  Safe (z (R i)) (z (M i j)) (z (R k)) (z (M k l)) ∧
  Safe (z (R i)) (z (M i j)) (z (M k l)) (z (B l)) ∧
  Safe (z (M i j)) (z (B j)) (z (R k)) (z (M k l)) ∧
  Safe (z (M i j)) (z (B j)) (z (M k l)) (z (B l))

def CleanDrawing (z : Space) := ∀ i j k l, i ≠ k → j ≠ l → Clean z i j k l

theorem nonplanar (h : CleanDrawing z) : False := by
  have ho : IsOpen {w | CleanDrawing w} := by
    simp only [CleanDrawing,Set.setOf_forall]
    iterate 6
      apply isOpen_iInter_of_finite
      intro
    simp only [Clean,Set.setOf_and]
    exact (open_safe _ _ _ _).inter ((open_safe _ _ _ _).inter
      ((open_safe _ _ _ _).inter (open_safe _ _ _ _)))
  obtain ⟨w,g,t⟩ := dense_gp.exists_mem_open ho ⟨z,h⟩
  apply GP.impossible g
  intro i j k l ik jl
  obtain ⟨a,b,c,d⟩ := t i j k l ik jl
  exact ⟨a.apart,b.apart,c.apart,d.apart⟩

end Seven.Parity
