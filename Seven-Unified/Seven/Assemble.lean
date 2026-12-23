import Seven.Cap
noncomputable section
open Classical RealInnerProductSpace Real
namespace Seven.Eight
variable {a b c : Frame} {p x y z : V} {v : ℝ → V} {s t : ℝ}
variable {F : N → Frame} {l : Four} {i j k : N}

theorem Rest.pair (r : Rest l i j k)
    (g : Trio p (F i) (F j) (F k)) {m n : N} (a : m ∉ Set.range l)
    (b : n ∉ Set.range l) (ne : m ≠ n) : Sep (F m) (F n) := by
  rcases (r.other _).mp a with rfl|rfl|rfl <;>
    rcases (r.other _).mp b with e|e|e <;> subst n <;>
    first | exact (ne rfl).elim | exact g.ab | exact g.ac | exact g.bc |
      exact g.ab.symm | exact g.ac.symm | exact g.bc.symm

theorem assemble (r : Rest l i j k) (h : ∀ t, Vertex (F (l t)) p)
    (d : ∀ t u, t ≠ u → Sep (F (l t)) (F (l u)))
    (g : Trio (-p) (F i) (F j) (F k)) : Cap F p l := by
  have c (t) (n) (hn : n ∉ Set.range l) : Sep (F (l t)) (F n) := by
    refine frame_sep (closedV (h t)) ?_ (pole_unit (h t))
    rcases (r.other _).mp hn with rfl|rfl|rfl
    · exact g.one
    · exact g.two
    · exact g.three
  refine ⟨?_,h⟩
  intro m n ne
  by_cases hm : m ∈ Set.range l
  · obtain ⟨t,rfl⟩ := hm
    by_cases hn : n ∈ Set.range l
    · obtain ⟨u,rfl⟩ := hn
      exact d t u (fun e => ne (congrArg l e))
    exact c _ _ hn
  by_cases hn : n ∈ Set.range l
  · obtain ⟨u,rfl⟩ := hn
    exact (c _ _ hm).symm
  exact r.pair g hm hn ne

def paste (F : N → Frame) (i j k : N) (a b c : Frame) (n : N) :=
  if n=i then a else if n=j then b else if n=k then c else F n

theorem Rest.eval (r : Rest l i j k) (F : N → Frame) (a b c : Frame) :
    paste F i j k a b c i = a ∧ paste F i j k a b c j = b ∧
    paste F i j k a b c k = c ∧ ∀ t, paste F i j k a b c (l t) = F (l t) := by
  refine ⟨by simp [paste],by simp [paste,r.ij.symm],by simp [paste,r.ik.symm,r.jk.symm],?_⟩
  intro t
  have e := mt (r.other (l t)).mpr (not_not.mpr (Set.mem_range_self t))
  simp only [not_or] at e
  simp [paste,e]

theorem replace_three (h : Cap F p l) (r : Rest l i j k) :
    Cap (paste F i j k a b c) p l ↔ Trio (-p) a b c := by
  obtain ⟨x,y,z,w⟩ := r.eval F a b c
  constructor
  · intro f
    simpa only [x,y,z] using f.trio r
  · intro e
    apply assemble r
    · intro t; rw [w];exact h.north t
    · intro t u ne;rw [w,w];exact h.pack (l.injective.ne ne)
    · rwa [x,y,z]

def Six (b : Frame) (a : Frame) :=
  ∀ i, ∃ j, a i = b j ∨ a i = -b j

theorem aligned_six (g : Compass p v) (h : Aligned p v a)
    (e : ⇑b = ![p,v 0,v 1]) : Six b a := by
  intro i
  have w : v 2 = -v 0 := by simpa using g.half 0
  have u : v 3 = -v 1 := by convert g.half 1 using 2;norm_num
  have m : v 4 = v 0 := by simpa using g.full 0
  have f : a i = p ∨ a i = v 0 ∨ a i = v 1 ∨ a i = -v 0 ∨ a i = -v 1 := by
    rcases h with h|h|h|h <;> have t := (h _).mp ⟨i,rfl⟩ <;>
      norm_num [w,u,m] at t <;> tauto
  rw [e]
  rcases f with f|f|f|f|f
  · exact ⟨0,.inl f⟩
  · exact ⟨1,.inl f⟩
  · exact ⟨2,.inl f⟩
  · exact ⟨1,.inr f⟩
  · exact ⟨2,.inr f⟩

theorem south_six (g : Compass p v) (h : Aligned (-p) v a)
    (e : ⇑b = ![p,v 0,v 1]) : Six b a := by
  obtain ⟨d,hd,_⟩ := blade g.neg 0
  have f := aligned_six g.neg h (b:=d) (by simpa using hd)
  intro i
  obtain ⟨j,k⟩ := f i
  rw [e]
  refine ⟨j,?_⟩
  rw [hd] at k
  fin_cases j <;> simp at k ⊢ <;> tauto

end Seven.Eight
