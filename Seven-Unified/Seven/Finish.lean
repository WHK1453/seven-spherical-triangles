import Seven.Assemble
noncomputable section
open Classical RealInnerProductSpace Real
namespace Seven.Eight
variable {a b c : Frame} {p x y z : V} {v : ℝ → V} {s t : ℝ}
variable {F : N → Frame} {l : Four} {i j k : N}

theorem four_cover {p : V} {F : Fin 4 → Frame} (h : ∀ i j, i ≠ j → Sep (F i) (F j))
    (hp : ∀ i, Vertex (F i) p) (x : V) :
    0 ≤ ⟪p,x⟫ ↔ ∃ i, x ∈ Closed (F i) := by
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
      ((w i).apart (w j) (h i j hij)) hs)
  · rintro ⟨i,hi⟩
    exact acute (w i).ip hi


def Deleted (F : N → Frame) := Packing F ∧ ∃ E d : Frame, (∀ n, Six E (F n)) ∧ Six E d ∧
    (∀ n, Sep (F n) d) ∧ ∀ x : V, x ∈ Closed d ∨ ∃ n, x ∈ Closed (F n)

set_option maxHeartbeats 800000 in
theorem completed (h : Cap F p l) (r : Rest l i j k) (g : Compass p v)
    (n : ∀ o, Aligned p v (F (l o)))
    (a : Ready (-p) v (F i)) (b : Ready (-p) v (F j)) (c : Ready (-p) v (F k)) :
    Deleted F := by
  obtain ⟨E,e,_⟩ := blade g 0
  have eq : ⇑E = ![p,v 0,v 1] := by simpa using e
  obtain ⟨d,_,w⟩ := blade g.neg 3
  have u := closedV w.vertices.1
  have m (z) (hz : z ∉ Set.range l) : Ready (-p) v (F z) := by
    rcases (r.other z).mp hz with rfl|rfl|rfl <;> assumption
  have sep (z) : Sep (F z) d := by
    by_cases hz : z ∈ Set.range l
    · obtain ⟨o,rfl⟩ := hz
      exact frame_sep (closedV (h.north o)) u h.unit
    exact (m z hz).missing g.neg w
  refine ⟨h.pack,E,d,?_,south_six g (.inr (.inr (.inr w))) eq,sep,?_⟩
  · intro z
    by_cases hz : z ∈ Set.range l
    · obtain ⟨o,rfl⟩ := hz
      exact aligned_six g (n o) eq
    exact south_six g (m z hz).align eq
  · intro x
    rcases le_total 0 ⟪p,x⟫ with t|t
    · obtain ⟨o,ho⟩ := (covers h.pack h.north x).mp t
      exact .inr ⟨_,ho⟩
    let B : Fin 4 → Frame := ![F i,F j,F k,d]
    have dp : ∀ o q, o ≠ q → Sep (B o) (B q) := by
      intro o q ne
      have t1 := h.pack r.ij
      have t2 := h.pack r.ik
      have t3 := h.pack r.jk
      fin_cases o <;> fin_cases q
      · exact (ne rfl).elim
      · exact t1
      · exact t2
      · exact sep i
      · exact (t1).symm
      · exact (ne rfl).elim
      · exact t3
      · exact sep j
      · exact (t2).symm
      · exact (t3).symm
      · exact (ne rfl).elim
      · exact sep k
      · exact (sep i).symm
      · exact (sep j).symm
      · exact (sep k).symm
      · exact (ne rfl).elim
    have pole {a : Frame} (e : Ready (-p) v a) : Vertex a (-p) := by
      rcases e with e|e|e <;> exact e.vertices.1
    have bp (o) : Vertex (B o) (-p) := by
      fin_cases o
      · exact pole a
      · exact pole b
      · exact pole c
      · exact w.vertices.1
    obtain ⟨o,ho⟩ := (four_cover dp bp x).mp (by rw [inner_neg_left];linarith)
    fin_cases o
    · exact .inr ⟨i,ho⟩
    · exact .inr ⟨j,ho⟩
    · exact .inr ⟨k,ho⟩
    · exact .inl ho

theorem deform_cap (h : Cap F p l) :
    ∃ G : ℝ → N → Frame, G 0 = F ∧ (∀ n, Tracks (fun t => G t n)) ∧
      (∀ t, ∀ o, G t (l o) = F (l o)) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, Cap (G t) p l) ∧ Deleted (G 1) := by
  obtain ⟨v,g,n⟩ := h.grid
  obtain ⟨i,j,k,r⟩ := rest_exists l
  obtain ⟨A,B,C,u,w,z,d,e,f,t,a,b,c⟩ := deform_three g.neg (h.trio r)
  let G := fun s => paste F i j k (A s) (B s) (C s)
  have fix (s : ℝ) := (r.eval F (A s) (B s) (C s)).2.2.2
  have good (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : Cap (G s) p l :=
    (replace_three h r).mpr (t s hs)
  refine ⟨G,?_,?_,fix,good,?_⟩
  · funext o
    simp only [G,paste,u,w,z]
    split_ifs <;> subst_vars <;> rfl
  · intro o
    by_cases h1 : o = i
    · simpa only [G,paste,if_pos h1] using (show Tracks A from d)
    by_cases h2 : o = j
    · simp only [G,paste,if_neg h1,if_pos h2];exact e
    by_cases h3 : o = k
    · simp only [G,paste,if_neg h1,if_neg h2,if_pos h3];exact f
    simp only [G,paste,if_neg h1,if_neg h2,if_neg h3]
    exact fun x => continuous_const (y:=F o x)
  · obtain ⟨i1,j1,k1,f1⟩ := r.eval F (A 1) (B 1) (C 1)
    apply completed (good 1 ⟨by norm_num,le_rfl⟩) r g
    · intro o; unfold G; rw [f1];exact n o
    · unfold G; rwa [i1]
    · unfold G; rwa [j1]
    · unfold G; rwa [k1]

end Seven.Eight
