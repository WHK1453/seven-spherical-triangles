import Seven.Rotations
import Seven.Stages
noncomputable section
open RealInnerProductSpace Real
open scoped Matrix
namespace Seven.Eight
variable {F : N → Frame} {l : Four} {p : V}

def Clock (G : ℝ → N → Frame) (p : V) (l : Four) :=
  ∃ v i j k, Compass p v ∧ (∀ t, Aligned p v (G 0 (l t))) ∧ Rest l i j k ∧
    Schedule (-p) v (fun t => G t i) (fun t => G t j) (fun t => G t k)

theorem timed_cap (h : Cap F p l) :
    ∃ G : ℝ → N → Frame, G 0 = F ∧ (∀ n, Tracks (fun t => G t n)) ∧
      (∀ t, ∀ o, G t (l o) = F (l o)) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, Cap (G t) p l) ∧ Deleted (G 1) ∧ Clock G p l := by
  obtain ⟨v,g,n⟩ := h.grid
  obtain ⟨i,j,k,r,A,B,C,u,w,z,d,e,f,t,a,b,c,sched⟩ := select_run h g.neg
  let G := fun s => paste F i j k (A s) (B s) (C s)
  have fix (s : ℝ) := (r.eval F (A s) (B s) (C s)).2.2.2
  have good (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : Cap (G s) p l :=
    (replace_three h r).mpr (t s hs)
  refine ⟨G,?_,?_,fix,good,?_,?_⟩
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

  · refine ⟨v,i,j,k,g,fun o => ?_,r,?_⟩
    · rw [show G 0 (l o) = F (l o) from fix 0 o];exact n o
    · have a1 : (fun t => G t i) = A := funext fun s => (r.eval F (A s) (B s) (C s)).1
      have b1 : (fun t => G t j) = B := funext fun s => (r.eval F (A s) (B s) (C s)).2.1
      have c1 : (fun t => G t k) = C := funext fun s => (r.eval F (A s) (B s) (C s)).2.2.1
      rwa [a1,b1,c1]

def Rotates (G : ℝ → N → Frame) (l : Four) (R : ℝ → N → SO3) :=
  Continuous R ∧ (∀ n, R 0 n = 1) ∧ (∀ t o, R t (l o) = 1) ∧
  (∀ t n, (R t n).val = cols (G t n) * (cols (G 0 n))ᵀ) ∧
  (∀ t n j, (R t n).val *ᵥ (G 0 n j).ofLp = (G t n j).ofLp)

theorem rotations_exist {G : ℝ → N → Frame} (d : ∀ n, Tracks (fun t => G t n))
    (w : ∀ t o, G t (l o) = G 0 (l o)) : ∃ R, Rotates G l R := by
  refine ⟨fun t n => rotationPath (d n) t,continuous_pi (fun n => rotation_continuous (d n)),
    fun n => Subtype.ext (rot_self _),?_,fun _ _ => rfl,fun _ _ _ => rot_vertex _ _ _⟩
  intro t o
  apply Subtype.ext
  change rot (G 0 (l o)) (G t (l o)) = 1
  rw [w t o,rot_self]

def Timed (X : Points) (q : S) (l : Four) :=
  ∃ (G : ℝ → N → Frame) (R : ℝ → N → SO3),
    pts (G 0) = X ∧ Continuous (fun t => pts (G t)) ∧
    (∀ t o, pts (G t) (l o) = X (l o)) ∧
    (∀ t ∈ UnitTime, Arrangement (pts (G t)) (sSup Angles) ∧
      Full (pts (G t)) q l ∧ Opposite (pts (G t)) q l) ∧
    Deleted (G 1) ∧ Clock G q.val l ∧ Rotates G l R

theorem timed_motion {X : Points} {q : S}
    (h : Arrangement X (sSup Angles)) (f : Full X q l) : Timed X q l := by
  obtain ⟨F,hp,rfl⟩ := get_frames h
  obtain ⟨G,e,d,w,k,u,c⟩ := timed_cap ((cap_iff hp q l).mp f)
  obtain ⟨R,a⟩ := rotations_exist (l:=l) d (fun t o => (w t o).trans (w 0 o).symm)
  refine ⟨G,R,congrArg pts e,continuous_pi fun n => continuous_pi fun i => d n i,
    fun t i => ?_,?_,u,c,a⟩
  · exact congrArg (fun b : Frame => ⇑b) (w t i)
  · intro t ht
    have b := k t ht
    exact ⟨realize b.pack,(cap_iff b.pack _ _).mpr b,opposite b⟩

end Seven.Eight
