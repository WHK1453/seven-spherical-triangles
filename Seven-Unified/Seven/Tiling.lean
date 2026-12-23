import Seven.Bounds

noncomputable section
open RealInnerProductSpace
namespace Seven

structure Wedge (b : Frame) (p : V) where
  u : V
  v : V
  iu : u ∈ Closed b
  iv : v ∈ Closed b
  ip : p ∈ Closed b
  dec : ∀ x y : V, ⟪x,y⟫ = ⟪p,x⟫*⟪p,y⟫ + ⟪u,x⟫*⟪u,y⟫ + ⟪v,x⟫*⟪v,y⟫
  pu : ⟪p,u⟫ = 0
  pv : ⟪p,v⟫ = 0
  uv : ⟪u,v⟫ = 0
  uu : ⟪u,u⟫ = 1
  vv : ⟪v,v⟫ = 1

variable {p : V} {b c : Frame}

theorem wedge_of (h : Vertex b p) : Nonempty (Wedge b p) := by
  obtain ⟨i,rfl⟩ := h
  have he : ∃ j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    fin_cases i
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  obtain ⟨j,k,ij,ik,jk⟩ := he
  refine ⟨⟨b j,b k,vertex_closed _ _,vertex_closed _ _,vertex_closed _ _,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x y
    rw [← b.sum_inner_mul_inner, Fin.sum_univ_three]
    simp only [real_inner_comm x]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact (ij rfl).elim | exact (ik rfl).elim | exact (jk rfl).elim | ring!
  all_goals rw [b.inner_eq_ite]; simp [*]

namespace Wedge
variable (w : Wedge b p) (z : Wedge c p)

def mid := w.u + w.v

theorem mid_perp : ⟪p,w.mid⟫ = 0 := by simp only [mid, inner_add_right,w.pu,w.pv,add_zero]

theorem mid_sq : ⟪w.mid,w.mid⟫ = 2 := by
  simp only [mid, inner_add_right, inner_add_left, w.uu, w.vv, w.uv,
    real_inner_comm w.u w.v]
  norm_num

theorem mid_bound {x : V} (hx : x ∈ Closed b) (hp : ⟪p,x⟫ = 0) :
    ‖x‖ ≤ ⟪w.mid,x⟫ := by
  have a := acute w.iu hx
  have d := acute w.iv hx
  have s := w.dec x x
  rw [real_inner_self_eq_norm_sq, hp] at s
  rw [mid, inner_add_left]
  nlinarith [mul_nonneg a d, norm_nonneg x]

theorem apart (h : Disjoint (Strict b) (Strict c)) : ⟪w.mid,z.mid⟫ ≤ 0 := by
  obtain ⟨x,hx,hb,hc⟩ := antipodal h
  have hp := acute z.ip hc
  rw [inner_neg_right] at hp
  have hx0 : ⟪p,x⟫ = 0 := le_antisymm (by linarith) (acute w.ip hb)
  have a := w.mid_bound hb hx0
  have d := z.mid_bound hc (by rw [inner_neg_right,hx0,neg_zero])
  rw [norm_neg, inner_neg_right] at d
  have h1 : 2 * ‖x‖ ≤ ⟪w.mid-z.mid,x⟫ := by rw [inner_sub_left]; linarith
  have h2 := real_inner_mul_inner_self_le (w.mid-z.mid) x
  rw [real_inner_self_eq_norm_sq x, inner_sub_left (x := w.mid)] at h2
  simp only [inner_sub_left, inner_sub_right, w.mid_sq, z.mid_sq,
    real_inner_comm w.mid z.mid] at h2
  have h3 := mul_self_le_mul_self (by positivity) h1
  rw [inner_sub_left] at h3
  apply nonpos_of_mul_nonpos_left _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
  nlinarith only [h2,h3]

theorem outside {x : V} (hp : 0 ≤ ⟪p,x⟫) (hx : x ∉ Closed b)
    (hm : 0 ≤ ⟪w.mid,x⟫) :
    ⟪w.mid,x⟫^2 < ⟪x,x⟫ - ⟪p,x⟫^2 := by
  have hr : ⟪w.u,x⟫ < 0 ∨ ⟪w.v,x⟫ < 0 := by
    by_contra! hc
    apply hx
    intro i
    rw [w.dec (b i) x]
    have hi := vertex_closed b i
    exact add_nonneg (add_nonneg (mul_nonneg (acute w.ip hi) hp)
      (mul_nonneg (acute w.iu hi) hc.1)) (mul_nonneg (acute w.iv hi) hc.2)
  rw [mid, inner_add_left] at hm ⊢
  rw [w.dec x x]
  rcases hr with h|h
  · nlinarith [mul_neg_of_neg_of_pos h (show 0 < ⟪w.v,x⟫ by linarith)]
  · nlinarith [mul_neg_of_pos_of_neg (show 0 < ⟪w.u,x⟫ by linarith) h]

def det (x y : V) := ⟪w.u,x⟫ * ⟪w.v,y⟫ - ⟪w.v,x⟫ * ⟪w.u,y⟫

theorem lagrange {x y : V} (hx : ⟪p,x⟫ = 0) (hy : ⟪p,y⟫ = 0) (t : V) :
    ⟪x,t⟫*⟪y,t⟫ + w.det x t * w.det y t = ⟪x,y⟫*(⟪t,t⟫ - ⟪p,t⟫^2) := by
  rw [w.dec x t, w.dec y t, w.dec x y, w.dec t t, hx, hy]
  unfold det
  ring

end Wedge

def sector (a d : ℝ) : Fin 3 :=
  if 0 < a+d then 0 else if 0 ≤ a-d then 1 else 2

theorem sector_pos {a d e f : ℝ}
    (ha : 0 ≤ a → a^2 < d^2) (he : 0 ≤ e → e^2 < f^2)
    (hs : sector a d = sector e f) : 0 < a*e + d*f := by
  have hv (x y : ℝ) (h : 0 ≤ x → x^2 < y^2) : x+y < 0 ∨ x-y < 0 := by
    by_contra! hn
    nlinarith [h (by linarith), mul_nonneg hn.1 hn.2]
  have u := hv a d ha
  have v := hv e f he
  have hh : (0 < a+d ∧ 0 < e+f ∧ a-d < 0 ∧ e-f < 0) ∨
      (a+d < 0 ∧ e+f < 0 ∧ 0 ≤ a-d ∧ 0 ≤ e-f) ∨
      (a+d ≤ 0 ∧ e+f ≤ 0 ∧ a-d < 0 ∧ e-f < 0) := by
    unfold sector at hs
    split_ifs at hs <;> first | contradiction | grind
  rcases hh with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩
  · nlinarith only [mul_pos h1 h2, mul_pos_of_neg_of_neg h3 h4]
  · nlinarith only [mul_pos_of_neg_of_neg h1 h2, mul_nonneg h3 h4]
  · nlinarith only [mul_nonneg_of_nonpos_of_nonpos h1 h2, mul_pos_of_neg_of_neg h3 h4]

abbrev Four := Fin 4 ↪ N

def HasFour (F : N → Frame) : Prop := ∃ p : V, ∃ s : Four, ∀ i, Vertex (F (s i)) p

def Tiles (F : N → Frame) : Prop := ∃ p : V, ∃ s : Four,
  (∀ i, Vertex (F (s i)) p) ∧
  (∀ x : V, 0 ≤ ⟪p,x⟫ ↔ ∃ i, x ∈ Closed (F (s i))) ∧
  (∀ j, j ∉ Set.range s → ∀ x ∈ Closed (F j), ⟪p,x⟫ ≤ 0)

theorem covers {F : N → Frame} (h : Packing F) {s : Four}
    (hp : ∀ i, Vertex (F (s i)) p) (x : V) :
    0 ≤ ⟪p,x⟫ ↔ ∃ i, x ∈ Closed (F (s i)) := by
  let w := fun i => Classical.choice (wedge_of (hp i))
  constructor
  · intro hx
    by_contra! hn
    let a := fun i => ⟪(w i).mid,x⟫
    let d := fun i => (w 0).det (w i).mid x
    have hs : 0 ≤ ⟪x,x⟫ - ⟪p,x⟫^2 := by
      rw [(w 0).dec x x]
      nlinarith [sq_nonneg ⟪(w 0).u,x⟫,sq_nonneg ⟪(w 0).v,x⟫]
    have he (i j) : a i * a j + d i * d j =
        ⟪(w i).mid,(w j).mid⟫ * (⟪x,x⟫ - ⟪p,x⟫^2) :=
      (w 0).lagrange (w i).mid_perp (w j).mid_perp x
    have hl (i) (hi : 0 ≤ a i) : a i ^ 2 < d i ^ 2 := by
      have hi' : a i ^ 2 < ⟪x,x⟫ - ⟪p,x⟫^2 := (w i).outside hx (hn i) hi
      have h1 := he i i
      rw [(w i).mid_sq] at h1
      nlinarith only [hi',h1]
    obtain ⟨i,j,hij,hh⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i => sector (a i) (d i)) (by simp)
    have hq := sector_pos (hl i) (hl j) hh
    rw [he] at hq
    exact hq.not_ge (mul_nonpos_of_nonpos_of_nonneg
      ((w i).apart (w j) (h (s.injective.ne hij))) hs)
  · rintro ⟨i,hi⟩
    exact acute (w i).ip hi

theorem tiling {F : N → Frame} (h : Packing F) (four : HasFour F) : Tiles F := by
  obtain ⟨p,s,hp⟩ := four
  refine ⟨p,s,hp,covers h hp,?_⟩
  intro j hj x hx
  by_contra! hn
  let c := ∑ i, F j i
  have hc : Continuous (fun t : ℝ => ⟪p, x + t • c⟫) :=
    continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
  have ha := (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
    (lt_mem_nhds (show 0 < ⟪p,x + (0:ℝ) • c⟫ by simpa using hn))
  obtain ⟨t,ht,hu⟩ := (ha.and (small_step (y := c) hx (fun i _ => centre (F j) i))).exists
  obtain ⟨i,hi⟩ := (covers h hp _).mp (le_of_lt ht)
  exact Set.disjoint_left.mp (mixed (h (show j ≠ s i from fun e => hj ⟨i,e.symm⟩))) hu hi

end Seven
