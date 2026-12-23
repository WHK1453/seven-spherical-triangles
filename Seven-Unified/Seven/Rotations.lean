import Seven.Eight
noncomputable section
open Matrix RealInnerProductSpace
namespace Seven.Eight

abbrev SO3 := Matrix.specialOrthogonalGroup I ℝ

def cols (a : Frame) : Matrix I I ℝ := Matrix.of fun i j => a j i

theorem gram (a : Frame) : (cols a)ᵀ * cols a = 1 := by
  ext i j
  have u := a.inner_eq_ite j i
  have e := EuclideanSpace.inner_eq_star_dotProduct (a j) (a i)
  rw [star_trivial] at e
  have z := e.symm.trans u
  rw [Matrix.one_apply]
  by_cases h : i = j
  · subst j; exact z
  · rw [if_neg h]; rw [if_neg (Ne.symm h)] at z; exact z

theorem gram' (a : Frame) : cols a * (cols a)ᵀ = 1 :=
  _root_.mul_eq_one_comm.mp (gram a)

def rot (a b : Frame) := cols b * (cols a)ᵀ

theorem rot_orth (a b : Frame) : rot a b * (rot a b)ᵀ = 1 := by
  unfold rot
  rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc (cols a)ᵀ,
    gram,Matrix.one_mul,gram']

theorem rot_self (a : Frame) : rot a a = 1 := gram' a

theorem rot_vertex (a b : Frame) (j : I) :
    rot a b *ᵥ (a j).ofLp = (b j).ofLp := by
  have h : rot a b * cols a = cols b := by
    rw [rot,Matrix.mul_assoc,gram,Matrix.mul_one]
  exact congrArg (fun M : Matrix I I ℝ => M.col j) h

variable {A : ℝ → Frame}

theorem rot_cont (d : Tracks A) : Continuous (fun t => rot (A 0) (A t)) := by
  have c : Continuous (fun t => cols (A t)) :=
    continuous_matrix fun i j => (PiLp.continuous_apply 2 (fun _ : I => ℝ) i).comp (d j)
  exact c.mul continuous_const

theorem rot_special (d : Tracks A) (t : ℝ) : (rot (A 0) (A t)).det = 1 := by
  let f := fun r => (rot (A 0) (A r)).det
  have h (r) : f r * f r = 1 := by
    have u := congrArg Matrix.det (rot_orth (A 0) (A r))
    rw [det_mul,det_transpose,det_one] at u
    exact u
  have z : f 0 = 1 := by simp [f,rot_self]
  have c : Continuous f := by
    have e (i j : I) : Continuous (fun r => rot (A 0) (A r) i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp (rot_cont d))
    simp only [f,det_fin_three]
    fun_prop
  change f t = 1
  by_contra ne
  have m : f t = -1 := by
    rcases mul_eq_zero.mp (show (f t-1)*(f t+1) = 0 by nlinarith [h t]) with u|u
    · exact (ne (by linarith)).elim
    · linarith
  obtain ⟨r,_,hr⟩ := isPreconnected_univ.intermediate_value
    (Set.mem_univ t) (Set.mem_univ (0:ℝ)) c.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f t) (f 0) by rw [m,z]; constructor <;> norm_num)
  have a := h r
  rw [hr] at a
  norm_num at a

def rotationPath (d : Tracks A) (t : ℝ) : SO3 :=
  ⟨rot (A 0) (A t),Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff I ℝ).mpr (rot_orth _ _),rot_special d t⟩⟩

theorem rotation_continuous (d : Tracks A) : Continuous (rotationPath d) :=
  (rot_cont d).subtype_mk _

end Seven.Eight
