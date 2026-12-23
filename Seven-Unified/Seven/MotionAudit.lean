import Seven.Complete
noncomputable section
open RealInnerProductSpace
namespace Seven.Eight.Audit

theorem fixed_label {A : Track} (ca : Tracks A) {x : ℝ → V} (cx : Continuous x)
    (hx : ∀ t ∈ UnitTime, Vertex (A t) (x t)) :
    ∃ j, ∀ t ∈ UnitTime, A t j = x t := by
  have h0 : (0:ℝ) ∈ UnitTime := ⟨le_rfl,zero_le_one⟩
  obtain ⟨j,hj⟩ := hx 0 h0
  let f := fun t => ⟪A t j,x t⟫
  have c : Continuous f := (ca j).inner cx
  have z : f 0 = 1 := by simp only [f,← hj,(A 0).inner_eq_ite,if_true]
  refine ⟨j,fun t ht => ?_⟩
  obtain ⟨k,hk⟩ := hx t ht
  by_cases e : j = k
  · exact e.symm ▸ hk
  have l : f t = 0 := by simp only [f,← hk,(A t).inner_eq_ite,if_neg e]
  obtain ⟨u,hu,he⟩ := isPreconnected_Icc.intermediate_value ht h0 c.continuousOn
    (show (1:ℝ)/2 ∈ Set.Icc (f t) (f 0) by rw [l,z]; constructor <;> norm_num)
  obtain ⟨m,hm⟩ := hx u hu
  unfold f at he
  rw [← hm,(A u).inner_eq_ite] at he
  split at he <;> norm_num at he

theorem unique_rotation {G : ℝ → N → Frame} {l : Four} {R S : ℝ → N → SO3}
    (h : Rotates G l R) (k : Rotates G l S) : R = S := by
  funext t n
  exact Subtype.ext ((h.2.2.2.1 t n).trans (k.2.2.2.1 t n).symm)

theorem exact_starts {p : V} {v : ℝ → V} {A B C : Track}
    (h : OrderedRun p v A B C) :
    ∃ s a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 ∧
    ∀ r ∈ UnitTime,
      Wheel (A (r/2)) p v s ∧
      Wheel (B (r/2)) p v (s+1+(1-r)*a) ∧
      Wheel (C (r/2)) p v (s+2+(1-r)*(a+b)) ∧
      Wheel (A ((1+r)/2)) p v ((1-r)*s) ∧
      Wheel (B ((1+r)/2)) p v ((1-r)*s+1) ∧
      Wheel (C ((1+r)/2)) p v ((1-r)*s+2) := by
  obtain ⟨s,a,b,c,ha,hb,hc,eq,f,g⟩ := h
  refine ⟨s,a,b,ha,hb,by linarith,fun r hr => ?_⟩
  obtain ⟨x,y,z,u,w,k,rfl,e,d,_⟩ := f r hr
  obtain ⟨i,j,l⟩ := g r hr
  refine ⟨u,?_,?_,?_,?_,?_⟩
  · rwa [show x+1+(1-r)*a = y by linarith]
  · rwa [show x+2+(1-r)*(a+b) = z by linarith]
  · rwa [show (1-r)*x = x+0-r*x by ring]
  · rwa [show (1-r)*x+1 = x+1-r*x by ring]
  · rwa [show (1-r)*x+2 = x+2-r*x by ring]

end Seven.Eight.Audit
