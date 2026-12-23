import Seven.Tiling
import Seven.Contact

noncomputable section
open RealInnerProductSpace
namespace Seven.Polar

structure D (a : Frame) (p : V) : Prop where
  h0 : ⟪a 0,p⟫ < 0
  h1 : ⟪a 1,p⟫ < 0
  h2 : 0 ≤ ⟪a 2,p⟫

def L (a : Frame) (p : V) : V := ⟪a 2,p⟫ • a 0 - ⟪a 0,p⟫ • a 2
def R (a : Frame) (p : V) : V := ⟪a 2,p⟫ • a 1 - ⟪a 1,p⟫ • a 2

variable {a b : Frame} {p x v : V}

theorem split3 (a : Frame) (x y : V) :
    ⟪x,y⟫ = ⟪a 0,x⟫ * ⟪a 0,y⟫ + ⟪a 1,x⟫ * ⟪a 1,y⟫ + ⟪a 2,x⟫ * ⟪a 2,y⟫ := by
  rw [← a.sum_inner_mul_inner,Fin.sum_univ_three]
  simp only [real_inner_comm x]

theorem D.cap (d : D a p) (h : x ∈ Closed a) (hn : x ≠ 0) (hp : 0 ≤ ⟪p,x⟫) :
    0 < ⟪a 2,x⟫ := by
  by_contra! hv
  obtain ⟨i,hi⟩ := pos_coord h hn
  rw [split3 a] at hp
  have h2 := mul_nonpos_of_nonneg_of_nonpos d.h2 hv
  have h0 := mul_nonpos_of_nonpos_of_nonneg d.h0.le (h 0)
  have h1 := mul_nonpos_of_nonpos_of_nonneg d.h1.le (h 1)
  fin_cases i
  · change 0 < ⟪a 0,x⟫ at hi
    linarith [mul_neg_of_neg_of_pos d.h0 hi]
  · change 0 < ⟪a 1,x⟫ at hi
    linarith [mul_neg_of_neg_of_pos d.h1 hi]
  · exact hi.not_ge hv

theorem D.step (d : D a p) (h : x ∈ Closed a) (hn : x ≠ 0) (hp : ⟪p,x⟫ = 0) :
    ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), x + t • (-p) ∈ Strict a := by
  apply small_step h
  intro i he
  rw [inner_neg_right,neg_pos]
  fin_cases i
  · exact d.h0
  · exact d.h1
  · exact ((d.cap h hn hp.ge).ne' he).elim

theorem D.disjoint_trace (d : D a p) (e : D b p) (hd : Disjoint (Strict a) (Strict b))
    (hx : x ∈ Closed a) (hy : x ∈ Closed b) (hp : ⟪p,x⟫ = 0) : x = 0 := by
  by_contra hn
  obtain ⟨t,ht,hu⟩ := ((d.step hx hn hp).and (e.step hy hn hp)).exists
  exact Set.disjoint_left.mp hd ht hu

theorem D.left (d : D a p) : L a p ∈ Closed a ∧ ⟪p,L a p⟫ = 0 ∧ 0 < ⟪a 2,L a p⟫ := by
  have h (i : I) : ⟪a i,L a p⟫ = ⟪a 2,p⟫ * (if i = 0 then 1 else 0)
      - ⟪a 0,p⟫ * (if i = 2 then 1 else 0) := by
    rw [L, inner_sub_right,real_inner_smul_right,real_inner_smul_right,a.inner_eq_ite,a.inner_eq_ite]
  refine ⟨fun i => ?_,?_,?_⟩
  · rw [h]
    split_ifs <;> linarith [d.h0,d.h2]
  · rw [real_inner_comm,L,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    ring
  · rw [h,if_neg (by decide : (2:I) ≠ 0),if_pos rfl]
    linarith [d.h0]

theorem D.right (d : D a p) : R a p ∈ Closed a ∧ ⟪p,R a p⟫ = 0 ∧ 0 < ⟪a 2,R a p⟫ := by
  have h (i : I) : ⟪a i,R a p⟫ = ⟪a 2,p⟫ * (if i = 1 then 1 else 0)
      - ⟪a 1,p⟫ * (if i = 2 then 1 else 0) := by
    rw [R, inner_sub_right,real_inner_smul_right,real_inner_smul_right,a.inner_eq_ite,a.inner_eq_ite]
  refine ⟨fun i => ?_,?_,?_⟩
  · rw [h]
    split_ifs <;> linarith [d.h1,d.h2]
  · rw [real_inner_comm,R,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    ring
  · rw [h,if_neg (by decide : (2:I) ≠ 1),if_pos rfl]
    linarith [d.h1]

theorem common_last {u v : V} (h : u ∈ Closed b) (k : v ∈ Closed b)
    (hu : 0 < ⟪b 2,u⟫) (hv : 0 < ⟪b 2,v⟫) : 0 < ⟪u,v⟫ := by
  rw [split3 b]
  exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (h _) (k _))
    (mul_nonneg (h _) (k _))) (mul_pos hu hv)

theorem dual_formula (a : Frame) (p y x : V) :
    ⟪a 2,p⟫ * ⟪x,y⟫ = ⟪a 0,x⟫ * ⟪L a p,y⟫ + ⟪a 1,x⟫ * ⟪R a p,y⟫ +
      ⟪p,x⟫ * ⟪a 2,y⟫ := by
  rw [split3 a x y,split3 a p x]
  simp only [L,R,inner_sub_left,real_inner_smul_left]
  ring

theorem trace_formula (a : Frame) {p x : V} (hx : ⟪p,x⟫ = 0) (y : V) :
    ⟪a 2,p⟫ * ⟪x,y⟫ = ⟪a 0,x⟫ * ⟪L a p,y⟫ + ⟪a 1,x⟫ * ⟪R a p,y⟫ := by
  rw [split3 a x y]
  rw [split3 a] at hx
  simp only [L,R,inner_sub_left,real_inner_smul_left]
  linear_combination ⟪a 2,y⟫ * hx

theorem D.projection (d : D a p) (hu : ‖p‖ = 1) (hx : x ∈ Closed a)
    (hp : 0 ≤ ⟪p,x⟫) :
    let z := x - ⟪p,x⟫ • p
    ⟪p,z⟫ = 0 ∧ 0 ≤ ⟪a 0,z⟫ ∧ 0 ≤ ⟪a 1,z⟫ ∧
    (0 < ⟪p,x⟫ → 0 < ⟪a 0,z⟫ ∧ 0 < ⟪a 1,z⟫ ∧ 0 < ⟪a 2,p⟫) := by
  have h0 := d.h0
  have h1 := d.h1
  simp only [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,
    mul_one,sub_self,true_and]
  refine ⟨sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hp h0.le).trans (hx 0)),
    sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hp h1.le).trans (hx 1)),fun ht => ?_⟩
  refine ⟨sub_pos.mpr ((mul_neg_of_pos_of_neg ht h0).trans_le (hx 0)),
    sub_pos.mpr ((mul_neg_of_pos_of_neg ht h1).trans_le (hx 1)),?_⟩
  by_contra! hh
  rw [split3 a] at ht
  linarith [mul_nonpos_of_nonpos_of_nonneg hh (hx 2),
    mul_nonpos_of_nonpos_of_nonneg h0.le (hx 0),mul_nonpos_of_nonpos_of_nonneg h1.le (hx 1)]

end Seven.Polar
