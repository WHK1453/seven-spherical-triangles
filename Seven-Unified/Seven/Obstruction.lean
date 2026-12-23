import Seven.Strand
noncomputable section
open RealInnerProductSpace
namespace Seven
open Trim Parity

theorem no_grid : GridObstruction := by
  intro a b g
  choose w hw using fun i j => cut (g.meet i j) (g.ordinary i j)
  choose r hr er using fun i => centers (a i) b (w i) g.blue (hw i)
  choose s hs es using fun j =>
    centers (b j) a (fun i => -w i j) g.red (fun i => (hw i j).symm)
  let P := fun k : I × I => Site (a k.1) (b k.2) (w k.1 k.2)
  obtain ⟨z,hz,uniq⟩ := select P (fun k => (hw k.1 k.2).meet)
    (fun _ _ _ h k e => Site.infinite h k e)
  let x := fun i j => z (i,j)
  have h (i j) : Site (a i) (b j) (w i j) (x i j) := hz (i,j)
  have diff (i j k l : I) (ik : i ≠ k) (jl : j ≠ l) : x i j ≠ x k l := by
    intro e
    have f : (i,j) ≠ (k,l) := by simp [ik]
    have t := (hw i j).only _ (h i j) (uniq _ _ f e)
    have u := (hw k l).only _ (h k l) (uniq _ _ f.symm e.symm)
    rw [e] at t
    exact (g.single i j k l _ t u).elim ik jl
  have mix (i j k l : I) (ik : i ≠ k) (jl : j ≠ l) :
      Divides (r i) (x i j) (s l) (x k l) := by
    have m := (hw i l).left _ (h i j).left (fun t =>
      Set.disjoint_left.mp (mixed (g.blue jl.symm)) t (h i j).right)
    have n := (hw i l).right _ (h k l).right (fun t =>
      Set.disjoint_left.mp (mixed (g.red ik)) t (h k l).left)
    refine ⟨(h i j).unit,(h k l).unit,diff i j k l ik jl,-w i l,?_,?_,es l i,?_⟩
    · rw [inner_neg_left,neg_pos];exact er i l
    · rw [inner_neg_left,neg_nonneg];exact m
    · rw [inner_neg_left,neg_nonpos];exact n
  let nodes : Node → V
    | .Q => 0
    | .R i => r i
    | .B j => s j
    | .M i j => x i j
  apply nonplanar (z := nodes)
  intro i j k l ik jl
  have u := h i j
  have v := h k l
  have d := diff i j k l ik jl
  exact ⟨(same (g.red ik) (hr i) (hr k) u.left v.left u.unit v.unit d).rr,
    (mix i j k l ik jl).rb,(mix k l i j ik.symm jl.symm).symm.br,
    (same (g.blue jl) (hs j) (hs l) u.right v.right u.unit v.unit d).bb⟩

theorem incidence : IncidenceLemma := incidence_of_grid no_grid

end Seven
