import Seven.Timetable
noncomputable section
open RealInnerProductSpace Real
namespace Seven.Eight
variable {a b c : Frame} {p : V} {v : ℝ → V}
variable {A B C X Y Z : Track}

theorem OrderedRun.copy (o : OrderedRun p v A B C)
    (x : ∀ r : ℝ, 0 ≤ r → X r = A r) (y : ∀ r : ℝ, 0 ≤ r → Y r = B r)
    (z : ∀ r : ℝ, 0 ≤ r → Z r = C r) : OrderedRun p v X Y Z := by
  obtain ⟨s,g,h,k,i,j,l,m,d,e⟩ := o
  refine ⟨s,g,h,k,i,j,l,m,?_,?_⟩
  · intro r hr
    have u : 0 ≤ r/2 := by linarith [hr.1]
    rw [x _ u,y _ u,z _ u]
    exact d r hr
  · intro r hr
    have u : 0 ≤ (1+r)/2 := by linarith [hr.1]
    rw [x _ u,y _ u,z _ u]
    exact e r hr

theorem run_tilt (g : Compass p v) (h : Tilt p a b c) :
    Runs (Schedule p v) p v a b c := by
  have miss := h.edge.2.2.1
  obtain ⟨y,w,s,k,d,e,r⟩ := h
  obtain ⟨D,i,m,u⟩ := spin k.circle r (blend s 0)
    (by unfold blend;fun_prop) (by simp [blend])
  have t (x : ℝ) (hx : x ∈ UnitTime) : Trio p a b (D x) := by
    obtain ⟨lo,hi⟩ := hx
    apply k.pack (u x) <;> unfold blend <;> nlinarith
  have f := (u 1).vertices.2.2
  simp only [blend,sub_self,zero_mul,mul_zero,zero_add,k.atOne] at f
  obtain ⟨U,V',W,j,l,n,du,dv,dw,good,ra,rb,rc,o⟩ :=
    run_polar g (t 1 ⟨by norm_num,le_rfl⟩) k.left.vertices.1 k.right.vertices.1 f
  let P := fun _ : ℝ => a
  let Q := fun _ : ℝ => b
  have da : Tracks P := fun b => continuous_const (y:=a b)
  have db : Tracks Q := fun j => continuous_const (y:=b j)
  have ja : P 1 = U 0 := j.symm
  have jb : Q 1 = V' 0 := l.symm
  have jc : D 1 = W 0 := n.symm
  have ea : splice P U 0 = a := by norm_num [splice,P]
  have eb : splice Q V' 0 = b := by norm_num [splice,Q]
  have ec : splice D W 0 = c := by norm_num [splice,i]
  refine ⟨splice P U,splice Q V',splice D W,ea,eb,ec,
    tracks_splice da du ja,tracks_splice db dv jb,tracks_splice m dw jc,?_,?_,?_,?_,
    .inr ⟨y,w,s,?_,d,e,?_,?_,?_⟩⟩
  · rintro x ⟨lo,hi⟩
    unfold splice
    split
    · exact t _ ⟨by linarith,by linarith⟩
    · exact good _ ⟨by linarith,by linarith⟩
  · norm_num [splice];exact ra
  · norm_num [splice];exact rb
  · norm_num [splice];exact rc
  · rwa [ea,eb]
  · rwa [ec]
  · rintro x ⟨lo,hi⟩
    rw [ea,eb]
    simp only [splice,if_pos (show x/2 ≤ 1/2 by linarith),show 2*(x/2) = x by ring]
    exact ⟨rfl,rfl,by simpa only [blend,mul_zero,add_zero] using u x⟩
  · rcases o with h|h
    · exact .inl (h.copy (latter_splice ja) (latter_splice jb) (latter_splice jc))
    · exact .inr (h.copy (latter_splice ja) (latter_splice jc) (latter_splice jb))

variable {F : N → Frame} {l : Four}

theorem select_run (h : Cap F p l) (g : Compass (-p) v) :
    ∃ i j k, Rest l i j k ∧ Runs (Schedule (-p) v) (-p) v (F i) (F j) (F k) := by
  obtain ⟨i,j,k,r⟩ := rest_exists l
  have t := h.trio r
  by_cases c : Vertex (F k) (-p)
  · by_cases a : Vertex (F i) (-p)
    · by_cases b : Vertex (F j) (-p)
      · obtain ⟨A,B,C,x,y,z,d,e,f,m,u,w,o,s⟩ := run_polar g t a b c
        exact ⟨i,j,k,r,A,B,C,x,y,z,d,e,f,m,u,w,o,
          .inl ⟨x.symm ▸ a,y.symm ▸ b,z.symm ▸ c,s⟩⟩
      exact ⟨_,_,_,r.rot.rot,run_tilt g (tilt_of t.rot.rot b)⟩
    exact ⟨_,_,_,r.rot,run_tilt g (tilt_of t.rot a)⟩
  exact ⟨_,_,_,r,run_tilt g (tilt_of t c)⟩

end Seven.Eight
