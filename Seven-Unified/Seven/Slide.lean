import Seven.Spin
noncomputable section
open Classical RealInnerProductSpace Real
namespace Seven.Eight
variable {a b c : Frame} {p x y z : V} {v : ℝ → V} {s t : ℝ}

def blend (s t r : ℝ) := (1-r)*s+r*t

def shift (s t j r : ℝ) := blend t (s+j) (min (2*r) 1) - max (2*r-1) 0 * s

theorem start_shift (s t j : ℝ) : shift s t j 0 = t := by norm_num [shift,blend]

theorem end_shift (s t j : ℝ) : shift s t j 1 = j := by
  norm_num [shift,blend]

theorem gap_law (s t u r : ℝ) (_h : 0 ≤ r) (k : r ≤ 1) :
    let A := shift s s 0 (r/2)
    let B := shift s t 1 (r/2)
    let C := shift s u 2 (r/2)
    A = s ∧ B-A-1 = (1-r)*(t-s-1) ∧ C-B-1 = (1-r)*(u-t-1) ∧
      A+3-C = s+3-u + r*((t-s-1)+(u-t-1)) := by
  have e : 2*(r/2) = r := by ring
  have m : r-1 ≤ 0 := by linarith
  simp only [shift,blend,e,min_eq_left k,max_eq_right m]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem turn_law (s t j r : ℝ) (h : 0 ≤ r) :
    shift s t j ((1+r)/2) = s+j-r*s := by
  have e : 2*((1+r)/2) = 1+r := by ring
  simp only [shift,blend,e,min_eq_right (show 1 ≤ 1+r by linarith),max_eq_left (show 0 ≤ 1+r-1 by linarith)]
  ring

theorem row_move (g : Compass p v) (h : TripleRow p v a b c) : Moving p v a b c := by
  obtain ⟨s,t,u,l,m,r,f,k,w⟩ := h
  obtain ⟨A,i,d,ha⟩ := spin g f (shift s s 0) (by unfold shift blend;fun_prop) (start_shift _ _ _)
  obtain ⟨B,j,e,hb⟩ := spin g k (shift s t 1) (by unfold shift blend;fun_prop) (start_shift _ _ _)
  obtain ⟨C,o,b',hc⟩ := spin g w (shift s u 2) (by unfold shift blend;fun_prop) (start_shift _ _ _)
  refine ⟨A,B,C,i,j,o,d,e,b',?_,.inl ?_,.inr (.inl ?_),.inr (.inr ?_)⟩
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

theorem polar_move (g : Compass p v) (h : Trio p a b c) (ha : Vertex a p)
    (hb : Vertex b p) (hc : Vertex c p) : Moving p v a b c := by
  rcases triple_order g h ha hb hc with w|w
  · exact row_move g w
  · exact (row_move g w).rot.rot.flip

def splice (A B : ℝ → Frame) (r : ℝ) := if r ≤ 1/2 then A (2*r) else B (2*r-1)

theorem tracks_splice {A B : ℝ → Frame} (f : Tracks A) (g : Tracks B)
    (h : A 1 = B 0) : Tracks (splice A B) := by
  intro i
  have d : Continuous (fun t : ℝ => A (2*t) i) := (f i).comp (by fun_prop : Continuous (fun t : ℝ => 2*t))
  have e : Continuous (fun t : ℝ => B (2*t-1) i) :=
    (g i).comp (by fun_prop : Continuous (fun t : ℝ => 2*t-1))
  have k := d.if_le e (continuous_id : Continuous (fun t : ℝ => t))
    (continuous_const (y:=(1:ℝ)/2)) (by intro t ht; change t = 1/2 at ht; rw [ht];norm_num;rw [h])
  convert k using 1
  funext t
  unfold splice
  simp only [id]
  split <;> rfl

theorem prepend {D : ℝ → Frame} (h : Moving p v a b (D 1)) (d : Tracks D)
    (k : ∀ t ∈ Set.Icc (0:ℝ) 1, Trio p a b (D t)) : Moving p v a b (D 0) := by
  obtain ⟨A,B,C,i,j,l,f,g,m,t,u,w,r⟩ := h
  let X := fun _ : ℝ => a
  let Y := fun _ : ℝ => b
  have sx : Tracks X := fun i => continuous_const (y:=a i)
  have sy : Tracks Y := fun i => continuous_const (y:=b i)
  refine ⟨splice X A,splice Y B,splice D C,?_,?_,?_,
    tracks_splice sx f i.symm,
    tracks_splice sy g j.symm,tracks_splice d m l.symm,?_,?_,?_,?_⟩
  · norm_num [splice,X]
  · norm_num [splice,Y]
  · norm_num [splice]
  · rintro s ⟨ls,hs⟩
    unfold splice
    split
    · exact k _ ⟨by linarith,by linarith⟩
    · exact t _ ⟨by linarith,by linarith⟩
  · norm_num [splice];exact u
  · norm_num [splice];exact w
  · norm_num [splice];exact r

theorem tilt_move (g : Compass p v) (h : Tilt p a b c) : Moving p v a b c := by
  obtain ⟨y,l,s,k,d,e,r⟩ := h
  obtain ⟨D,i,m,w⟩ := spin k.circle r (blend s 0)
    (by unfold blend;fun_prop) (by simp [blend])
  have t (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : Trio p a b (D u) := by
    obtain ⟨lo,hi⟩ := hu
    apply k.pack (w u) <;> unfold blend <;> nlinarith
  have f := (w 1).vertices.2.2
  simp only [blend,sub_self,zero_mul,mul_zero,add_zero,zero_add,k.atOne] at f
  have o := polar_move g (t 1 ⟨by norm_num,le_rfl⟩) k.left.vertices.1 k.right.vertices.1 f
  rw [← i]
  exact prepend o m t

theorem deform_three (g : Compass p v) (h : Trio p a b c) : Moving p v a b c := by
  rcases (classification g).mp h with w|w|w|w|w
  · exact row_move g w
  · exact (row_move g w).rot.rot.flip
  · exact tilt_move g w
  · exact (tilt_move g w).rot.rot
  · exact (tilt_move g w).rot

end Seven.Eight
