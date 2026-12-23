import Seven.Finish
noncomputable section
open Classical RealInnerProductSpace Real
namespace Seven.Eight
variable {a b c : Frame} {p x y z : V} {v : ℝ → V} {s t : ℝ}
variable {F : N → Frame} {l : Four} {i j k : N}

variable {m : Four}

theorem two_of_four (P : Fin 4 → Prop)
    (h : ∀ r s t, r ≠ s → r ≠ t → s ≠ t → P r → P s → P t → False) :
    ∃ r s, r ≠ s ∧ ¬P r ∧ ¬P s := by
  by_cases a : P 0 <;> by_cases b : P 1 <;> by_cases c : P 2 <;> by_cases d : P 3
  all_goals
    first
    | exact (h 0 1 2 (by decide) (by decide) (by decide) a b c).elim
    | exact (h 0 1 3 (by decide) (by decide) (by decide) a b d).elim
    | exact (h 0 2 3 (by decide) (by decide) (by decide) a c d).elim
    | exact (h 1 2 3 (by decide) (by decide) (by decide) b c d).elim
    | exact ⟨0,1,by decide,a,b⟩
    | exact ⟨0,2,by decide,a,c⟩
    | exact ⟨0,3,by decide,a,d⟩
    | exact ⟨1,2,by decide,b,c⟩
    | exact ⟨1,3,by decide,b,d⟩
    | exact ⟨2,3,by decide,c,d⟩

theorem Cap.twice (h : Cap F p l) (u : ‖x‖ = 1) (ne : x ≠ p) :
    ∃ r s, r ≠ s ∧ x ∉ Closed (F (l r)) ∧ x ∉ Closed (F (l s)) := by
  apply two_of_four
  intro r s t rs rt st a b c
  have tr : Trio p (F (l r)) (F (l s)) (F (l t)) :=
    ⟨h.unit,closedV (h.north r),closedV (h.north s),closedV (h.north t),
     h.pack (l.injective.ne rs),h.pack (l.injective.ne rt),h.pack (l.injective.ne st)⟩
  exact ne (tr.unique u a b c)

theorem Cap.meets (_h : Cap F p l) (k : Cap F x m) :
    ∃ o, Vertex (F (l o)) x := by
  obtain ⟨i,j,w,r⟩ := rest_exists l
  by_contra! hn
  have e (t) : m t = i ∨ m t = j ∨ m t = w := by
    apply (r.other _).mp
    rintro ⟨o,eq⟩
    exact hn o (by rw [eq];exact k.north t)
  have a := e 0
  have b := e 1
  have c := e 2
  have d := e 3
  have f := m.injective
  have inj : ∀ r s : Fin 4, m r = m s → r = s := fun _ _ h' => f h'
  grind

theorem Cap.orth (h : Cap F p l) (k : Cap F x m) (ne : x ≠ p) : ⟪x,p⟫ = 0 := by
  obtain ⟨o,e⟩ := h.meets k
  obtain ⟨i,rfl⟩ := e
  obtain ⟨j,f⟩ := h.north o
  rw [← f,(F (l o)).inner_eq_ite,if_neg (fun u => ne ((congrArg (F (l o)) u).trans f))]

theorem grid_sign {E : Frame} (h : Six E a) (g : Six E b) (e : Vertex a y) :
    Vertex b y ∨ Vertex b (-y) := by
  obtain ⟨i,rfl⟩ := e
  obtain ⟨j,z⟩ := h i
  have t : ∃ k, ⟪b k,a i⟫ ≠ 0 := by
    by_contra! f
    have u := b.sum_repr' (a i)
    simp only [f,zero_smul,Finset.sum_const_zero] at u
    exact norm_ne_zero_iff.mp (by rw [a.norm_eq_one];norm_num : ‖a i‖ ≠ 0) u.symm
  obtain ⟨k,hk⟩ := t
  obtain ⟨l,w⟩ := g k
  have eq : l = j := by
    by_contra ne
    apply hk
    rcases w with w|w <;> rcases z with z|z <;>
      simp [w,z,E.inner_eq_ite,ne]
  subst l
  suffices b k = a i ∨ b k = -(a i) from this.imp (fun r => ⟨k,r⟩) (fun r => ⟨k,r⟩)
  rcases w with w|w <;> rcases z with z|z <;> simp [z,w]

theorem Cap.sign (h : Cap F p l) (e : ∃ t, Vertex (F (l t)) y) (o : Fin 4) :
    Vertex (F (l o)) y ∨ Vertex (F (l o)) (-y) := by
  obtain ⟨t,k⟩ := e
  obtain ⟨v,g,f⟩ := h.grid
  obtain ⟨E,d,_⟩ := blade g 0
  have eq : ⇑E = ![p,v 0,v 1] := by simpa using d
  exact grid_sign (aligned_six g (f t) eq) (aligned_six g (f o) eq) k

theorem four_at (hp : Packing F) {a b c d : N}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (x1 : Vertex (F a) y) (x2 : Vertex (F b) y) (x3 : Vertex (F c) y)
    (x4 : Vertex (F d) y) : ∃ m, Cap F y m := by
  let f : Fin 4 → N := ![a,b,c,d]
  have hi : Function.Injective f := by
    intro u v e
    fin_cases u <;> fin_cases v <;> simp [f] at e ⊢ <;> grind
  refine ⟨⟨f,hi⟩,hp,?_⟩
  intro t
  change Vertex (F (f t)) y
  fin_cases t
  · exact x1
  · exact x2
  · exact x3
  · exact x4

end Seven.Eight
