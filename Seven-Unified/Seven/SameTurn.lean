import Seven.MotionAudit
noncomputable section
open Matrix RealInnerProductSpace
namespace Seven.Eight
variable {A B C : Track} {p : V} {v : ℝ → V}

theorem rot_ext {d : Frame} {U W : Matrix I I ℝ}
    (h : ∀ i, U *ᵥ (d i).ofLp = W *ᵥ (d i).ofLp) : U = W := by
  have e : U * cols d = W * cols d := by
    ext i j
    exact congrFun (h j) i
  have m := congrArg (fun M => M * (cols d)ᵀ) e
  simpa only [Matrix.mul_assoc,gram',Matrix.mul_one] using m

theorem follows (d : Tracks A) {x : ℝ → V} (c : Continuous x)
    (w : ∀ r ∈ UnitTime, Vertex (A r) (x r)) {r : ℝ} (hr : r ∈ UnitTime) :
    rot (A 0) (A r) *ᵥ (x 0).ofLp = (x r).ofLp := by
  obtain ⟨j,k⟩ := Audit.fixed_label d c w
  rw [← k 0 ⟨le_rfl,zero_le_one⟩,← k r hr,rot_vertex]

theorem fan_action (d : Tracks A) {x y : ℝ → V} (c : Continuous x) (e : Continuous y)
    (h : ∀ r ∈ UnitTime, Fan (A r) p (x r) (y r)) {r : ℝ} (hr : r ∈ UnitTime) :
    let U := rot (A 0) (A r)
    U *ᵥ p.ofLp = p.ofLp ∧ U *ᵥ (x 0).ofLp = (x r).ofLp ∧ U *ᵥ (y 0).ofLp = (y r).ofLp :=
  ⟨follows d (continuous_const (y:=p)) (fun t ht => (h t ht).vertices.1) hr,
    follows d c (fun t ht => (h t ht).vertices.2.1) hr,
    follows d e (fun t ht => (h t ht).vertices.2.2) hr⟩

theorem together (a : Tracks A) (b : Tracks B) (c : Tracks C)
    {x y : ℝ → V} (u : Continuous x) (w : Continuous y)
    (m : ∀ r ∈ UnitTime, Fan (A r) p (x r) (y r) ∧
      Fan (B r) p (y r) (-(x r)) ∧ Fan (C r) p (-(x r)) (-(y r)))
    (r : ℝ) (hr : r ∈ UnitTime) :
    rot (A 0) (A r) = rot (B 0) (B r) ∧ rot (A 0) (A r) = rot (C 0) (C r) := by
  obtain ⟨ap,ax,ay⟩ := fan_action a u w (fun t ht => (m t ht).1) hr
  obtain ⟨bp,by',bx⟩ := fan_action b w u.neg (fun t ht => (m t ht).2.1) hr
  obtain ⟨cp,cx,cy⟩ := fan_action c u.neg w.neg (fun t ht => (m t ht).2.2) hr
  have un {U : Matrix I I ℝ} {z : ℝ → V}
      (e : U *ᵥ (-(z 0)).ofLp = (-(z r)).ofLp) :
      U *ᵥ (z 0).ofLp = (z r).ofLp := by
    change U *ᵥ -(z 0).ofLp = -(z r).ofLp at e
    rwa [mulVec_neg,neg_inj] at e
  have s (j : I) := ((m 0 ⟨le_rfl,zero_le_one⟩).1 _).mp ⟨j,rfl⟩
  constructor
  · apply rot_ext (d:=A 0)
    intro j
    rcases s j with e|e|e <;> rw [e]
    · exact ap.trans bp.symm
    · exact ax.trans (un (z:=x) bx).symm
    · exact ay.trans by'.symm
  · apply rot_ext (d:=A 0)
    intro j
    rcases s j with e|e|e <;> rw [e]
    · exact ap.trans cp.symm
    · exact ax.trans (un (z:=x) cx).symm
    · exact ay.trans (un (z:=y) cy).symm

def finalPart (A : Track) (r : ℝ) := A ((1+r)/2)

theorem tracks_final (a : Tracks A) : Tracks (finalPart A) :=
  fun j => (a j).comp (by fun_prop : Continuous (fun r : ℝ => (1+r)/2))

theorem ordered_sync (g : Compass p v) (a : Tracks A) (b : Tracks B) (c : Tracks C)
    (h : OrderedRun p v A B C) (r : ℝ) (hr : r ∈ UnitTime) :
    rot (finalPart A 0) (finalPart A r) = rot (finalPart B 0) (finalPart B r) ∧
    rot (finalPart A 0) (finalPart A r) = rot (finalPart C 0) (finalPart C r) := by
  obtain ⟨s,_,_,_,_,_,_,_,_,k⟩ := h
  let x := fun t : ℝ => v (s-t*s)
  let y := fun t : ℝ => v (s-t*s+1)
  have u : Continuous x := (continuous_circle g).comp (by fun_prop : Continuous (fun t : ℝ => s-t*s))
  have w : Continuous y := (continuous_circle g).comp (by fun_prop : Continuous (fun t : ℝ => s-t*s+1))
  apply together (p:=p) (tracks_final a) (tracks_final b) (tracks_final c) u w _ r hr
  intro t ht
  obtain ⟨i,j,l⟩ := k t ht
  simp only [Wheel,add_zero,show s+1-t*s = s-t*s+1 by ring,
    show s+2-t*s = s-t*s+2 by ring,show s-t*s+1+1 = s-t*s+2 by ring,
    show s-t*s+2+1 = s-t*s+1+2 by ring,g.half] at i j l
  exact ⟨i,j,l⟩

end Seven.Eight
