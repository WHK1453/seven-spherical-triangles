import Seven.Strict

noncomputable section
open RealInnerProductSpace
namespace Seven

structure Arc where
  l : ℝ
  r : ℝ
  ordered : l ≤ r
  short : r < l + 1

def Far (a b : Arc) := a.l+1 < b.l ∨ b.l+1 < a.l ∨ a.r+1 < b.r ∨ b.r+1 < a.r

def Rays (v : ℝ → V) (p : V) (a : Frame) (s : Arc) :=
  ∃ t u : ℝ, 0 < t ∧ 0 < u ∧
    ((Polar.L a p = t • v s.l ∧ Polar.R a p = u • v s.r) ∨
     (Polar.L a p = t • v s.r ∧ Polar.R a p = u • v s.l))

structure Family (n : ℕ) where
  p : V
  unit : ‖p‖ = 1
  dir : ℝ → V
  near : ∀ s t, s ≤ t+1 → t ≤ s+1 → 0 ≤ ⟪dir s,dir t⟫
  oct : ℕ → Frame
  atD : ∀ i, i < n → Polar.D (oct i) p
  apart : ∀ i j, i < n → j < n → i ≠ j → Disjoint (Strict (oct i)) (Strict (oct j))
  tr : ℕ → Arc
  rays : ∀ i, i < n → Rays dir p (oct i) (tr i)

theorem endpoint_bound {x y : V} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : 0 ≤ ⟪x,y⟫) : 0 ≤ ⟪r • x,s • y⟫ := by
  rw [real_inner_smul_left,real_inner_smul_right]
  exact mul_nonneg hr.le (mul_nonneg hs.le h)

theorem Family.far {n : ℕ} (f : Family n) (i j : ℕ)
    (hi : i < n) (hj : j < n) (hij : i ≠ j) : Far (f.tr i) (f.tr j) := by
  have h := Polar.strict_endpoints (f.atD i hi) (f.atD j hj) f.unit (f.apart i j hi hj hij)
  unfold Far
  by_contra! hh
  have a := f.near _ _ hh.2.1 hh.1
  have b := f.near _ _ hh.2.2.2 hh.2.2.1
  obtain ⟨t,u,ht,hu,he⟩ := f.rays i hi
  obtain ⟨v,w,hv,hw,hg⟩ := f.rays j hj
  rcases he with ⟨e,g⟩|⟨e,g⟩ <;> rcases hg with ⟨k,l⟩|⟨k,l⟩ <;> rw [e,g,k,l] at h
  · exact h.1.elim (not_lt.mpr (endpoint_bound ht hv a)) (not_lt.mpr (endpoint_bound hu hw b))
  · exact h.2.elim (not_lt.mpr (endpoint_bound ht hw a)) (not_lt.mpr (endpoint_bound hu hv b))
  · exact h.2.elim (not_lt.mpr (endpoint_bound ht hw b)) (not_lt.mpr (endpoint_bound hu hv a))
  · exact h.1.elim (not_lt.mpr (endpoint_bound ht hv b)) (not_lt.mpr (endpoint_bound hu hw a))

theorem strict_lift {n : ℕ} (f : Family n) (i j : ℕ)
    (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    1 < max |(f.tr i).l - (f.tr j).l| |(f.tr i).r - (f.tr j).r| := by
  have h := f.far i j hi hj hij
  rw [lt_max_iff,lt_abs,lt_abs]
  unfold Far at h
  grind

def Avoid (s : ℝ) (a : Arc) := a.l = a.r ∨ s+1 ≤ a.l ∨ a.r ≤ s

def MeetsOpposite (s : ℝ) (a : Arc) := a.l ≤ s-1 ∨ s+2 ≤ a.r

structure PoleRow (m : ℕ) where
  start : ℕ → ℝ
  sorted : ∀ i j, i < j → j < m → start i + 1 ≤ start j

theorem four_of_points {F : N → Frame} {x : V} {a b c d : N}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ha : Vertex (F a) x) (hb : Vertex (F b) x) (hc : Vertex (F c) x)
    (hd : Vertex (F d) x) : HasFour F := by
  let f : Fin 4 → N := ![a,b,c,d]
  have inj : Function.Injective f := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp [f] at he ⊢ <;> grind
  refine ⟨x,⟨f,inj⟩,?_⟩
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

end Seven
