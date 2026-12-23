import Seven.SameTurn
noncomputable section
open Classical Matrix
namespace Seven.Eight
variable {A B C : Track} {p : V} {v : ℝ → V}
variable {G : ℝ → N → Frame} {R : ℝ → N → SO3} {l : Four}

theorem row_sync (g : Compass p v) (a : Tracks A) (b : Tracks B) (c : Tracks C)
    (h : RowRun p v A B C) (t : ℝ) (ht : t ∈ Set.Icc (1/2 : ℝ) 1) :
    rot (A (1/2)) (A t) = rot (B (1/2)) (B t) ∧
    rot (A (1/2)) (A t) = rot (C (1/2)) (C t) := by
  have k : 2*t-1 ∈ UnitTime := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have e : (1+(2*t-1))/2 = t := by ring
  rcases h with m|m
  · simpa only [finalPart,add_zero,e] using ordered_sync g a b c m _ k
  · simpa only [finalPart,add_zero,e] using (ordered_sync g a c b m _ k).symm

def turnStart (F : N → Frame) (p : V) (l : Four) : ℝ :=
  if ∀ n, n ∉ Set.range l → Vertex (F n) (-p) then 1/2 else 3/4

def SharedTurn (G : ℝ → N → Frame) (p : V) (l : Four) (R : ℝ → N → SO3) :=
  let a := turnStart (G 0) p l
  ∀ t ∈ Set.Icc a 1, ∀ n m, n ∉ Set.range l → m ∉ Set.range l →
    (R t n).val * (R a n).valᵀ = (R t m).val * (R a m).valᵀ

theorem relative_formula (h : Rotates G l R) (a t : ℝ) (n : N) :
    (R t n).val * (R a n).valᵀ = rot (G a n) (G t n) := by
  rw [h.2.2.2.1,h.2.2.2.1,transpose_mul,transpose_transpose,Matrix.mul_assoc,
    ← Matrix.mul_assoc (cols (G 0 n))ᵀ,gram,Matrix.one_mul]
  rfl

theorem shared_turn (d : Continuous (fun t => pts (G t))) (k : Clock G p l)
    (h : Rotates G l R) : SharedTurn G p l R := by
  have e (n : N) : Tracks (fun t => G t n) :=
    fun j => (continuous_apply j).comp ((continuous_apply n).comp d)
  obtain ⟨v,g1,g2,g3,g,_,r,o⟩ := k
  let a := turnStart (G 0) p l
  intro t ht
  have both : rot (G a g1) (G t g1) = rot (G a g2) (G t g2) ∧
      rot (G a g1) (G t g1) = rot (G a g3) (G t g3) := by
    change t ∈ Set.Icc a 1 at ht
    rcases o with ⟨x,y,z,w⟩|⟨_,_,_,_,_,_,nz,_,w⟩
    · have u : a = 1/2 := by
        apply if_pos
        intro n hn
        rcases (r.other n).mp hn with rfl|rfl|rfl <;> assumption
      rw [u] at ht ⊢
      exact row_sync g.neg (e g1) (e g2) (e g3) w t ht
    · have u : a = 3/4 := if_neg (fun f => nz (f g3 r.rot.rot.outside))
      rw [u] at ht ⊢
      have m : 2*t-1 ∈ Set.Icc (1/2:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      have tr (n) : Tracks (latter (fun s => G s n)) := tracks_final (e n)
      have b := row_sync g.neg (tr g1) (tr g2) (tr g3) w _ m
      simpa only [latter,show (1+(1:ℝ)/2)/2 = 3/4 by norm_num,
        show (1+(2*t-1))/2 = t by ring] using b
  have same (n) (hn : n ∉ Set.range l) :
      (R t n).val * (R a n).valᵀ = rot (G a g1) (G t g1) := by
    rw [relative_formula h]
    rcases (r.other n).mp hn with rfl|rfl|rfl
    · rfl
    · exact both.1.symm
    · exact both.2.symm
  exact fun n m hn hm => (same n hn).trans (same m hm).symm

end Seven.Eight
