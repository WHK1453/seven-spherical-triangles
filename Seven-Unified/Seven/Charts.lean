import Seven.Bank
import Seven.Labels
import Seven.Reduction
noncomputable section
open Classical
namespace Seven

set_option maxHeartbeats 2000000 in
theorem make_cross {F : N → Frame} {p : V} {t : ℕ} (hp : Packing F) (hu : ‖p‖ = 1)
    (ty : Typed F p) (h : (crossers F p).card = t+1) :
    Nonempty (Crossing.Chart F (poles F p).card (poles F (-p)).card
      (north F p).card (south F p).card t) := by
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (crossers F p).card by omega)
  obtain ⟨v,g,h0⟩ := bar_anchor hu (ty.c k hk)
  obtain ⟨np,ns⟩ := Finset.mem_sdiff.mp hk
  obtain ⟨n⟩ := make_bank hp g.neg h0.neg (q:=p) (neg_neg p).symm
    (fun a => np_ne np (.inl a) rfl) (fun a => ns (Finset.mem_union_left _ a)) (n_disj F p) ty.n
  obtain ⟨d⟩ := make_bank hp g h0 (q:=-p) rfl
    (fun a => np_ne np (.inr a) rfl) (fun a => ns (Finset.mem_union_right _ a)) (s_disj F p) ty.s
  let E := (crossers F p).erase k
  have he : E.card = t := by unfold E; rw [Finset.card_erase_of_mem hk,h];omega
  obtain ⟨r,m,ev,hm⟩ := list_bars (S:=E) g hp (fun i hi => ty.c i (Finset.mem_erase.mp hi).2) he
  obtain ⟨b⟩ := label_all hk h n.pol d.pol n.arc d.arc m
  have hh (i) (hi : i < t) := (hm i hi).2.2
  have ec (i) (hi : i < t) := Finset.mem_sdiff.mp (Finset.mem_erase.mp (m.mem i hi)).2
  have eu (i j) (hi : i < t) (hj : j < (north F p).card) : m.idx i ≠ n.arc.idx j := by
    intro e
    apply (ec i hi).2
    rw [e]
    exact Finset.mem_union_left _ (n.arc.mem j hj)
  have ed (i j) (hi : i < t) (hj : j < (south F p).card) : m.idx i ≠ d.arc.idx j := by
    intro e
    apply (ec i hi).2
    rw [e]
    exact Finset.mem_union_right _ (d.arc.mem j hj)
  refine ⟨⟨n.side,d.side,r,ev,?_,?_,?_,?_,?_,?_,?_,?_,b.fn,b.inj,v,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    exact h0.bounds g (hp (Finset.mem_erase.mp (m.mem i hi)).1.symm)
      (hh i hi).mem (hm i hi).1 (hm i hi).2.1
  · intro i j hi hj
    exact (hh i hi).gap (hp (np_ne (ec i hi).1 (.inl (n.pol.mem j hj)))) (n.pp j hj).mem
  · intro i j hi hj
    exact (hh i hi).gap (hp (np_ne (ec i hi).1 (.inr (d.pol.mem j hj)))) (d.pp j hj).mem
  · intro i j hi hj
    exact (n.ss j hj).avoid g.neg (hp (eu i j hi hj).symm) (hh i hi).mem
  · intro i j hi hj
    exact (d.ss j hj).avoid g (hp (ed i j hi hj).symm) (hh i hi).mem
  · intro i j hi hj _ l u
    exact (hh i hi).neg.contact g.neg (n.ss j hj) (hp (eu i j hi hj)) l u
  · intro i j hi hj _ l u
    exact (hh i hi).contact g (d.ss j hj) (hp (ed i j hi hj)) l u
  · intro i j hi hj
    have ne := np_ne (Finset.mem_filter.mp (d.arc.mem j hj)).1 (.inl (n.pol.mem i hi))
    exact (d.ss j hj).avoid g (hp ne) (n.pp i hi).mem
  · intro i hi s hs
    rw [b.p1 i hi]
    rcases hs with rfl|rfl
    · exact (n.pp i hi).starts
    · exact (n.pp i hi).ends
  · intro i hi s hs
    rw [b.p2 i hi]
    rcases hs with rfl|rfl
    · exact (d.pp i hi).starts
    · exact (d.pp i hi).ends
  · intro j hj eq
    rw [b.p3 j hj]
    exact (n.ss j hj).point g.neg eq
  · intro j hj eq
    rw [b.p4 j hj]
    exact (d.ss j hj).point g eq
  · rw [b.p5,show (4:ℝ) = 0+4 by norm_num,g.full]
    exact h0.vert
  · intro i hi
    rw [b.p6 i hi]
    exact (hh i hi).vert

theorem chart_realization : ChartRealization := by
  intro F p hp hu ty ha hb _ _
  cases h : (crossers F p).card with
  | zero => exact make_uncut hp ty (by omega) hb
  | succ t => exact make_cross hp hu ty h

end Seven
