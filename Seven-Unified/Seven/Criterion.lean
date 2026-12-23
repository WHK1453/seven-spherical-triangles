import Seven.Switch
noncomputable section
open Classical RealInnerProductSpace Real
namespace Seven.Eight
variable {a b c : Frame} {p x y z : V} {v : ℝ → V} {s t : ℝ}
variable {F : N → Frame} {l : Four} {i j k : N}

def Rigid (F : N → Frame) :=
  ∃ p l, Cap F p l ∧ ∃ z, ∀ n, n ∉ Set.range l → Vertex (F n) z

structure Slant (F : N → Frame) (p : V) (l : Four) (i j k : N) (y : V)
    (v : ℝ → V) (s : ℝ) : Prop where
  cap : Cap F p l
  rest : Rest l i j k
  hinge : Hinged (-p) (F i) (F j) y v
  lo : 0 < s
  hi : s < 1
  last : Wheel (F k) (-y) v s

variable (d : Slant F p l i j k y v s)
include d

theorem Slant.u : ‖y‖ = 1 := pole_unit d.hinge.left.vertices.2.1

theorem Slant.eqtr : ⟪y,p⟫ = 0 := by
  have e := (d.hinge.circle.hor 1).1
  rwa [d.hinge.atOne,inner_neg_left,inner_neg_right,neg_neg] at e

theorem Slant.np : -y ≠ p := ne_orth (by rw [norm_neg,d.u]) (by rw [inner_neg_left,d.eqtr,neg_zero])

theorem Slant.notShared : ¬ ∃ z, ∀ n, n ∉ Set.range l → Vertex (F n) z := by
  rintro ⟨z,h⟩
  have a := h _ d.rest.outside
  have b := h _ d.rest.rot.outside
  have c := h _ d.rest.rot.rot.outside
  have e := (d.cap.trio d.rest).unique (pole_unit a) (closedV a) (closedV b) (closedV c)
  have t : Tilt (-p) (F i) (F j) (F k) := ⟨_,_,_,d.hinge,d.lo,d.hi,d.last⟩
  exact t.edge.2.2.1 (e ▸ c)

theorem Slant.only {m : Four} (h : Cap F x m) (ne : x ≠ p) : x = y := by
  have xp := d.cap.orth h ne
  have xq : x ≠ -p := ne_orth h.unit (by rw [inner_neg_right,xp,neg_zero])
  obtain ⟨r,t,rt,hr,ht⟩ := h.twice d.cap.unit ne.symm
  have out {o} (ho : p ∉ Closed (F (m o))) : m o ∉ Set.range l := by
    rintro ⟨a,e⟩
    exact ho (by rw [← e]; exact closedV (d.cap.north a))
  have u := (d.rest.other _).mp (out hr)
  have w := (d.rest.other _).mp (out ht)
  have diff := m.injective.ne rt
  have twice : (Vertex (F i) x ∧ Vertex (F j) x) ∨
      (Vertex (F k) x ∧ (Vertex (F i) x ∨ Vertex (F j) x)) := by
    have a := h.north r
    have b := h.north t
    grind
  rcases twice with ⟨a,b⟩|⟨c,ab⟩
  · rcases (d.hinge.left x).mp a with e|e|e
    · contradiction
    · exact e
    rw [e] at b
    exact (no_neg (closedV d.hinge.right.vertices.2.2)
      (pole_unit d.hinge.right.vertices.2.2) (by rw [neg_neg];exact closedV b)).elim
  have g := d.hinge.circle
  have z : x = -y := by
    rcases (d.last x).mp c with e|e|e
    · exact e
    · have f := g.plus (s:=s) (t:=1) (by linarith [d.lo]) (by linarith [d.hi])
      rw [← e,d.hinge.atOne,inner_neg_right,xp] at f
      norm_num at f
    · have f := g.plus (s:=s+1) (t:=1) (by linarith [d.lo]) (by linarith [d.hi])
      rw [← e,d.hinge.atOne,inner_neg_right,xp] at f
      norm_num at f
  rw [z] at ab
  rcases ab with a|b
  · exact (no_neg (closedV d.hinge.left.vertices.2.1) d.u (closedV a)).elim
  · exact (no_neg (closedV d.hinge.right.vertices.2.1) d.u (closedV b)).elim

theorem Slant.switch (hit : ∃ t, Vertex (F (l t)) y) :
    ∃ m, Cap F y m ∧ ∀ n, n ∉ Set.range m → Vertex (F n) (-y) := by
  obtain ⟨a,b,ab,fa,fb⟩ := d.cap.twice (by rw [norm_neg,d.u]) d.np
  have u := (d.cap.sign hit a).resolve_right (fun e => fa (closedV e))
  have w := (d.cap.sign hit b).resolve_right (fun e => fb (closedV e))
  have r := d.rest
  obtain ⟨m,h⟩ := four_at d.cap.pack (l.injective.ne ab)
    (fun e => r.outside ⟨a,e⟩) (fun e => r.rot.outside ⟨a,e⟩)
    (fun e => r.outside ⟨b,e⟩) (fun e => r.rot.outside ⟨b,e⟩) r.ij
    u w d.hinge.left.vertices.2.1 d.hinge.right.vertices.2.1
  refine ⟨m,h,?_⟩
  intro n hn
  have no : ¬Vertex (F n) y := fun f => no_neg (closedV f) d.u (h.south hn)
  by_cases f : n ∈ Set.range l
  · obtain ⟨o,rfl⟩ := f
    exact (d.cap.sign hit o).resolve_left no
  rcases (r.other _).mp f with rfl|rfl|rfl
  · exact (no d.hinge.left.vertices.2.1).elim
  · exact (no d.hinge.right.vertices.2.1).elim
  · exact d.last.vertices.1

theorem Slant.rigid_iff : Rigid F ↔ ∃ t, Vertex (F (l t)) y := by
  constructor
  · rintro ⟨x,m,h,z,hz⟩
    by_cases e : x = p
    · subst x
      apply False.elim
      apply d.notShared
      refine ⟨z,fun n hn => hz n ?_⟩
      rintro ⟨a,rfl⟩
      exact no_neg (closedV (h.north a)) d.cap.unit (d.cap.south hn)
    rw [← d.only h e]
    exact d.cap.meets h
  · intro h
    obtain ⟨m,u,w⟩ := d.switch h
    exact ⟨y,m,u,-y,w⟩

end Seven.Eight
