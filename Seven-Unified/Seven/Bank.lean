import Seven.Base
noncomputable section
open Classical
namespace Seven
structure Bank (F : N → Frame) (p q : V) (v : ℝ → V) (S : Finset N) where
  side : Crossing.Side (poles F q).card S.card
  pol : Indexing (poles F q) (poles F q).card
  arc : Indexing S S.card
  pp : ∀ i, i < (poles F q).card → Pole q v (F (pol.idx i)) (side.pol.start i)
  ss : ∀ j, j < S.card → Short p v (F (arc.idx j)) (side.short.tr j)

theorem make_bank {F : N → Frame} {p q : V} {v : ℝ → V} {k : N} {S : Finset N}
    (hp : Packing F) (g : Compass p v) (h0 : Bar p v (F k) 0 0) (eq : q = -p)
    (np : k ∉ poles F q) (ns : k ∉ S) (ds : Disjoint S (poles F q))
    (ex : ∀ i ∈ S, ∃ e : Equiv.Perm I, Polar.D ((F i).reindex e) p) :
    Nonempty (Bank F p q v S) := by
  subst q
  obtain ⟨r,m,hm⟩ := list_poles g.neg hp (Finset.Subset.refl (poles F (-p))) rfl
  obtain ⟨f,l,hl⟩ := list_short (S:=S) g hp Crossing.Out (fun i hi =>
    short_out g h0 (hp (show k ≠ i from fun e => ns (e.symm ▸ hi))) (ex i hi))
  refine ⟨⟨⟨r,f,?_,fun j hj => (hl j hj).1,?_⟩,m,l,fun i hi => (hm i hi).2.2,
    fun j hj => (hl j hj).2⟩⟩
  · intro i hi
    have ne : k ≠ m.idx i := by intro e; apply np; rw [e]; exact m.mem i hi
    exact h0.bounds g (hp ne) (hm i hi).2.2.mem (hm i hi).1 (hm i hi).2.1
  · intro i j hi hj
    exact (hl j hj).2.hit g (hm i hi).2.2 (hp (apart_sets ds (l.mem j hj) (m.mem i hi)))
end Seven
