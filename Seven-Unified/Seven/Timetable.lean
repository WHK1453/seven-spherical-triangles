import Seven.Eight
noncomputable section
open RealInnerProductSpace Real
namespace Seven.Eight
variable {a b c : Frame} {p : V} {v : ℝ → V}
abbrev UnitTime := Set.Icc (0:ℝ) 1
abbrev Track := ℝ → Frame

def OrderedRun (p : V) (v : ℝ → V) (A B C : Track) :=
  ∃ s g₁ g₂ g₃ : ℝ, 0 ≤ g₁ ∧ 0 ≤ g₂ ∧ 0 ≤ g₃ ∧ g₁+g₂+g₃ = 1 ∧
  (∀ r ∈ UnitTime, ∃ x y z : ℝ,
    Wheel (A (r/2)) p v x ∧ Wheel (B (r/2)) p v y ∧ Wheel (C (r/2)) p v z ∧
    x = s ∧ y-x-1 = (1-r)*g₁ ∧ z-y-1 = (1-r)*g₂ ∧ x+3-z = g₃+r*(g₁+g₂)) ∧
  (∀ r ∈ UnitTime,
    Wheel (A ((1+r)/2)) p v (s+0-r*s) ∧
    Wheel (B ((1+r)/2)) p v (s+1-r*s) ∧
    Wheel (C ((1+r)/2)) p v (s+2-r*s))

def RowRun (p : V) (v : ℝ → V) (A B C : Track) :=
  OrderedRun p v A B C ∨ OrderedRun p v A C B

def Runs (P : Track → Track → Track → Prop) (p : V) (v : ℝ → V) (a b c : Frame) :=
  ∃ A B C : Track, A 0 = a ∧ B 0 = b ∧ C 0 = c ∧ Tracks A ∧ Tracks B ∧ Tracks C ∧
  (∀ t ∈ UnitTime, Trio p (A t) (B t) (C t)) ∧
  Ready p v (A 1) ∧ Ready p v (B 1) ∧ Ready p v (C 1) ∧ P A B C

theorem ordered_run (g : Compass p v) (h : TripleRow p v a b c) :
    Runs (OrderedRun p v) p v a b c := by
  obtain ⟨s,t,u,l,m,r,f,k,w⟩ := h
  obtain ⟨A,i,d,ha⟩ := spin g f (shift s s 0) (by unfold shift blend;fun_prop) (start_shift _ _ _)
  obtain ⟨B,j,e,hb⟩ := spin g k (shift s t 1) (by unfold shift blend;fun_prop) (start_shift _ _ _)
  obtain ⟨C,o,b',hc⟩ := spin g w (shift s u 2) (by unfold shift blend;fun_prop) (start_shift _ _ _)
  refine ⟨A,B,C,i,j,o,d,e,b',?_,.inl ?_,.inr (.inl ?_),.inr (.inr ?_),?_⟩
  · rintro y ⟨hy,hu⟩
    apply triple_pack g
    refine ⟨_,_,_,?_,?_,?_,ha y,hb y,hc y⟩
    all_goals
      have hi : min (2*y) (1:ℝ) ≤ 1 := min_le_right _ _
      have lo : 0 ≤ min (2*y) (1:ℝ) := le_min (by linarith) (by norm_num)
      unfold shift blend
      nlinarith
  · simpa only [end_shift] using ha 1
  · simpa only [end_shift] using hb 1
  · simpa only [end_shift] using hc 1
  · refine ⟨s,t-s-1,u-t-1,s+3-u,by linarith,by linarith,by linarith,by ring,?_,?_⟩
    · intro x hx
      exact ⟨_,_,_,ha _,hb _,hc _,gap_law s t u x hx.1 hx.2⟩
    · intro x hx
      rw [← turn_law s s 0 x hx.1,← turn_law s t 1 x hx.1,← turn_law s u 2 x hx.1]
      exact ⟨ha _,hb _,hc _⟩

theorem run_polar (g : Compass p v) (h : Trio p a b c) (ha : Vertex a p)
    (hb : Vertex b p) (hc : Vertex c p) : Runs (RowRun p v) p v a b c := by
  rcases triple_order g h ha hb hc with w|w
  · obtain ⟨A,B,C,i,j,k,d,e,f,t,l,m,n,o⟩ := ordered_run g w
    exact ⟨A,B,C,i,j,k,d,e,f,t,l,m,n,.inl o⟩
  · obtain ⟨A,B,C,i,j,k,d,e,f,t,l,m,n,o⟩ := ordered_run g w
    exact ⟨A,C,B,i,k,j,d,f,e,fun x hx => (t x hx).rot.rot.flip,l,n,m,.inr o⟩

def latter (A : Track) : Track := fun r => A ((1+r)/2)

def Schedule (p : V) (v : ℝ → V) (A B C : Track) :=
  (Vertex (A 0) p ∧ Vertex (B 0) p ∧ Vertex (C 0) p ∧ RowRun p v A B C) ∨
  (∃ y w s, Hinged p (A 0) (B 0) y w ∧ 0 < s ∧ s < 1 ∧ ¬ Vertex (C 0) p ∧
    (∀ r ∈ UnitTime, A (r/2) = A 0 ∧ B (r/2) = B 0 ∧ Wheel (C (r/2)) (-y) w ((1-r)*s)) ∧
    RowRun p v (latter A) (latter B) (latter C))

theorem latter_splice {A B : Track} (h : A 1 = B 0) (r : ℝ) (hr : 0 ≤ r) :
    latter (splice A B) r = B r := by
  unfold latter splice
  split
  · have e : r = 0 := by linarith
    rw [e];norm_num;exact h
  · rw [show 2*((1+r)/2)-1 = r by ring]

end Seven.Eight
