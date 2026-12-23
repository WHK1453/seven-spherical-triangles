import Seven.Slide
noncomputable section
open Classical RealInnerProductSpace Real
namespace Seven.Eight
variable {a b c : Frame} {p x y z : V} {v : ℝ → V} {s t : ℝ}
variable {F : N → Frame} {l : Four} {i j k : N}

structure Cap (F : N → Frame) (p : V) (l : Four) : Prop where
  pack : Packing F
  north : ∀ t, Vertex (F (l t)) p

structure Rest (l : Four) (i j k : N) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  other : ∀ n, n ∉ Set.range l ↔ n = i ∨ n = j ∨ n = k

theorem Rest.rot (r : Rest l i j k) : Rest l j k i :=
  ⟨r.jk,r.ij.symm,r.ik.symm,fun n => by rw [r.other];tauto⟩

theorem Rest.outside (r : Rest l i j k) : i ∉ Set.range l := (r.other i).mpr (.inl rfl)

theorem rest_exists (l : Four) : ∃ i j k, Rest l i j k := by
  let S := (Finset.univ.image l)ᶜ
  have h : S.card = 3 := by
    rw [Finset.card_compl,Finset.card_image_of_injective _ l.injective]
    simp [N]
  let f : I ≃ ↥S := (Finset.equivFinOfCardEq h).symm
  have e {i j : I} (ne : i ≠ j) : (f i).val ≠ (f j).val :=
    fun a => ne (f.injective (Subtype.ext a))
  have t (n) : n ∉ Set.range l ↔ n ∈ S := by simp [S,Set.mem_range]
  refine ⟨(f 0).val,(f 1).val,(f 2).val,e (by decide),e (by decide),e (by decide),?_⟩
  intro n
  rw [t]
  constructor
  · intro hn
    obtain ⟨z,hz⟩ := f.surjective ⟨n,hn⟩
    have he : (f z).val = n := congrArg Subtype.val hz
    rw [← he];fin_cases z <;> simp
  · rintro (rfl|rfl|rfl) <;> exact Subtype.property _

theorem Cap.unit (h : Cap F p l) : ‖p‖ = 1 := pole_unit (h.north 0)

theorem Cap.south (h : Cap F p l) (hi : i ∉ Set.range l) : -p ∈ Closed (F i) := by
  intro j
  rw [inner_neg_right,neg_nonneg,real_inner_comm]
  by_contra! e
  let z := ∑ r, F i r
  have hc : Continuous (fun t : ℝ => ⟪p,F i j + t • z⟫) :=
    continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨t,ht,hu⟩ := ((hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
    (lt_mem_nhds (show 0 < ⟪p,F i j + (0:ℝ) • z⟫ by simpa using e)) |>.and
    (small_step (y:=z) (vertex_closed (F i) j) (fun r _ => centre _ r))).exists
  obtain ⟨m,hm⟩ := (covers h.pack h.north _).mp (le_of_lt ht)
  exact Set.disjoint_left.mp (mixed (h.pack (show i ≠ l m from fun eq => hi ⟨m,eq.symm⟩))) hu hm

theorem Cap.trio (h : Cap F p l) (r : Rest l i j k) : Trio (-p) (F i) (F j) (F k) :=
  ⟨by rw [norm_neg,h.unit],h.south r.outside,h.south r.rot.outside,h.south r.rot.rot.outside,
    h.pack r.ij,h.pack r.ik,h.pack r.jk⟩

theorem cap_of_contained (hp : Packing F) (u : ‖p‖ = 1)
    (h : ∀ t, p ∈ Closed (F (l t))) : Cap F p l := by
  refine ⟨hp,fun t => ?_⟩
  obtain ⟨r,s,w,tr,ts,tw,rs,rw',sw⟩ :=
    (show ∀ t : Fin 4, ∃ r s w, t ≠ r ∧ t ≠ s ∧ t ≠ w ∧ r ≠ s ∧ r ≠ w ∧ s ≠ w by decide) t
  have d := hp (l.injective.ne tr)
  rcases boundary_kind (h t) u (fun a => Set.disjoint_left.mp (mixed d) a (h r)) with z|⟨o,e⟩
  · exact z
  have k : Trio p (F (l r)) (F (l s)) (F (l w)) :=
    ⟨u,h r,h s,h w,hp (l.injective.ne rs),hp (l.injective.ne rw'),hp (l.injective.ne sw)⟩
  have a := k.unique (x := -(F (l t) o)) (by rw [norm_neg,(F (l t)).norm_eq_one o])
    (e.opposite (h r) d) (e.opposite (h s) (hp (l.injective.ne ts)))
    (e.opposite (h w) (hp (l.injective.ne tw)))
  exact (no_neg (h t) u (by rw [← a,neg_neg];exact vertex_closed _ _)).elim

theorem Cap.grid (h : Cap F p l) : ∃ v, Compass p v ∧ ∀ t, Aligned p v (F (l t)) := by
  obtain ⟨v,g,w⟩ := pole_anchor (h.north 3)
  have e (i : Fin 4) (hi : i ≠ 3) :
      ∃ t, 0 ≤ t ∧ t ≤ 2 ∧ Pole p v (F (l i)) t := by
    obtain ⟨t,a,b,c⟩ := pole_locate g (h.north i)
    exact ⟨t,a,w.around c (h.pack (l.injective.ne hi.symm)) b,c⟩
  obtain ⟨a,la,ua,fa⟩ := e 0 (by decide)
  obtain ⟨b,lb,ub,fb⟩ := e 1 (by decide)
  obtain ⟨c,lc,uc,fc⟩ := e 2 (by decide)
  have ab := fa.split fb (h.pack (l.injective.ne (by decide)))
  have ac := fa.split fc (h.pack (l.injective.ne (by decide)))
  have bc := fb.split fc (h.pack (l.injective.ne (by decide)))
  have m {t : ℝ} {d : Frame} (f : Pole p v d t) (r : t = 0 ∨ t = 1 ∨ t = 2) :
      Aligned p v d := by
    rcases r with rfl|rfl|rfl
    · exact .inl (wheel_of g f)
    · exact .inr (.inl (wheel_of g f))
    · exact .inr (.inr (.inl (wheel_of g f)))
  unfold Crossing.Split at ab ac bc
  refine ⟨v,g,?_⟩
  intro i
  fin_cases i
  · exact m fa (by grind)
  · exact m fb (by grind)
  · exact m fc (by grind)
  · exact .inr (.inr (.inr (wheel_of g w)))

end Seven.Eight
