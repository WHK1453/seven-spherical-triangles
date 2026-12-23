import Seven.Tilt
noncomputable section
open Classical RealInnerProductSpace Real
namespace Seven.Eight
variable {a b c : Frame} {p x y z : V} {v : ℝ → V} {s t : ℝ}

theorem frame_eq (h : ∀ i, a i = b i) : a = b := by
  exact DFunLike.ext _ _ h

theorem blade (g : Compass p v) (s : ℝ) :
    ∃ a : Frame, ⇑a = ![p,v s,v (s+1)] ∧ Wheel a p v s := by
  have hp (t : ℝ) := (g.hor t).1
  have up (t : ℝ) := (g.hor t).2
  have ph (t : ℝ) : ⟪v t,p⟫ = 0 := (real_inner_comm _ _).trans (hp t)
  have j : ⟪v (s+1),v s⟫ = 0 := (real_inner_comm _ _).trans (right_angle g s)
  have orth : Orthonormal ℝ ![p,v s,v (s+1)] := by
    apply orthonormal_iff_ite.mpr
    intro i k
    fin_cases i <;> fin_cases k <;> simp [hp,ph,right_angle g,j,g.unit,up]
  obtain ⟨d,h⟩ := frame_of orth
  refine ⟨d,h,fan_of ⟨0,?_⟩ ⟨1,?_⟩ ⟨2,?_⟩ (hp _) (hp _) (right_angle g _)⟩ <;>
    rw [h] <;> rfl

def Tracks (A : ℝ → Frame) := ∀ i, Continuous (fun r => A r i)

theorem spin (g : Compass p v) (h : Wheel a p v s) (f : ℝ → ℝ) (hf : Continuous f)
    (z : f 0 = s) : ∃ A : ℝ → Frame, A 0 = a ∧ Tracks A ∧ ∀ r, Wheel (A r) p v (f r) := by
  choose D eq w using fun t => blade g (f t)
  have e (i : I) : ∃ j, D 0 j = a i := by
    apply (w 0 _).mpr
    rw [z]
    exact (h _).mp ⟨i,rfl⟩
  choose l hl using e
  have inj : Function.Injective l := fun i j k =>
    a.orthonormal.linearIndependent.injective ((hl i).symm.trans ((congrArg (D 0) k).trans (hl j)))
  let m : Equiv.Perm I := Equiv.ofBijective l ⟨inj,inj.surjective_of_finite (Equiv.refl I)⟩
  let A := fun t => (D t).reindex m.symm
  refine ⟨A,frame_eq (fun i => ?_),?_,?_⟩
  · unfold A; rw [OrthonormalBasis.reindex_apply];exact hl i
  · intro i
    have ct (j : I) : Continuous (fun t => D t j) := by
      simp only [eq]
      fin_cases j
      · exact continuous_const
      · exact (continuous_circle g).comp hf
      · exact (continuous_circle g).comp (hf.add continuous_const)
    simp only [A,OrthonormalBasis.reindex_apply]
    exact ct _
  · intro r x
    rw [show A r = (D r).reindex m.symm from rfl,(permute _ _).2.2]
    exact w r x

def Aligned (p : V) (v : ℝ → V) (a : Frame) :=
  Wheel a p v 0 ∨ Wheel a p v 1 ∨ Wheel a p v 2 ∨ Wheel a p v 3

def Ready (p : V) (v : ℝ → V) (a : Frame) :=
  Wheel a p v 0 ∨ Wheel a p v 1 ∨ Wheel a p v 2

theorem Ready.align (h : Ready p v a) : Aligned p v a := by
  unfold Ready at h
  unfold Aligned
  tauto

theorem Ready.missing (g : Compass p v) (h : Ready p v a) (k : Wheel b p v 3) : Sep a b := by
  rcases h with h|h|h <;> exact wheel_sep g h k (by norm_num) (by norm_num)

def Moving (p : V) (v : ℝ → V) (a b c : Frame) :=
  ∃ A B C : ℝ → Frame, A 0 = a ∧ B 0 = b ∧ C 0 = c ∧
  Tracks A ∧ Tracks B ∧ Tracks C ∧
  (∀ t ∈ Set.Icc (0:ℝ) 1, Trio p (A t) (B t) (C t)) ∧
  Ready p v (A 1) ∧ Ready p v (B 1) ∧ Ready p v (C 1)

theorem Moving.rot (h : Moving p v a b c) : Moving p v b c a := by
  obtain ⟨A,B,C,l,m,n,d,e,f,k,u,w,r⟩ := h
  exact ⟨B,C,A,m,n,l,e,f,d,fun t ht => (k t ht).rot,w,r,u⟩

theorem Moving.flip (h : Moving p v a b c) : Moving p v b a c := by
  obtain ⟨A,B,C,l,m,n,d,e,f,k,u,w,r⟩ := h
  exact ⟨B,A,C,m,l,n,e,d,f,fun t ht => (k t ht).flip,w,u,r⟩

end Seven.Eight
