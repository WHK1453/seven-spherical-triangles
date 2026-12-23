import Seven.Orbit
noncomputable section
open Classical Matrix RealInnerProductSpace
namespace Seven.Eight
abbrev Bits := I → Bool

def bits (d a : Frame) : Bits := fun i => decide (Vertex a (d i))
def pick (d : Frame) (f : Bits) (i : I) := if f i then d i else -d i

theorem signed_order {E d a : Frame} (u : Six E d) (w : Six E a) :
    ∃ σ : Equiv.Perm I, ∀ i, a (σ i) = pick d (bits d a) i := by
  have z (i : I) : Vertex a (pick d (bits d a) i) := by
    have e := grid_sign u w (show Vertex d (d i) from ⟨i,rfl⟩)
    by_cases h : Vertex a (d i)
    · simp [pick,bits,h]
    · simpa [pick,bits,h] using e.resolve_left h
  unfold Vertex at z
  choose f hf using z
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have e := (hf i).symm.trans ((congrArg a eq).trans (hf j))
    have t := congrArg (fun x : V => ⟪d i,x⟫) e
    simp only [pick] at t
    split_ifs at t <;> simp [inner_neg_right,d.inner_eq_ite,ne] at t
  exact ⟨Equiv.ofBijective f ⟨inj,inj.surjective_of_finite (Equiv.refl I)⟩,hf⟩

theorem bits_ne {E d a b : Frame} (u : Six E d) (w : Six E a) (k : Six E b)
    (sep : Sep a b) : bits d a ≠ bits d b := by
  intro e
  obtain ⟨σ,s⟩ := signed_order u w
  obtain ⟨τ,t⟩ := signed_order u k
  apply Set.disjoint_left.mp sep (centre a)
  intro i
  obtain ⟨j,rfl⟩ := τ.surjective i
  rw [t,← e,← s]
  exact centre a _

def withFace (F : N → Frame) (d : Frame) : Option N → Frame
  | none => d
  | some n => F n

theorem enumerate_faces {F : N → Frame} {E d : Frame} (h : Packing F)
    (u : Six E d) (w : ∀ i, Six E (F i)) (s : ∀ n, Sep (F n) d) :
    Function.Bijective (fun i => bits d (withFace F d i)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by decide⟩
  intro i j e
  by_contra ne
  cases i <;> cases j
  · exact ne rfl
  · exact bits_ne u u (w _) (s _).symm e
  · exact bits_ne u (w _) u (s _) e
  · exact bits_ne u (w _) (w _) (h (fun x => ne (congrArg some x))) e

theorem bits_match {F G : N → Frame} {d e : Frame} (σ : Equiv.Perm I)
    (h : Function.Bijective (fun i => bits d (withFace F d i)))
    (k : Function.Bijective (fun i => bits e (withFace G e i))) :
    ∃ ρ : Equiv.Perm N, ∀ n i, bits e (G (ρ n)) (σ i) = bits d (F n) i := by
  have m (n : N) : ∃ j, bits e (G j) = fun i => bits d (F n) (σ.symm i) := by
    obtain ⟨j,hj⟩ := k.2 (fun i => bits d (F n) (σ.symm i))
    cases j with
    | some j => exact ⟨j,hj⟩
    | none =>
      have bad : (none : Option N) = some n := by
        apply h.1
        funext i
        have b := congrFun hj (σ i)
        simp only [withFace,Equiv.symm_apply_apply] at b ⊢
        rw [← b]
        simp [bits,show Vertex e (e (σ i)) from ⟨_,rfl⟩,show Vertex d (d i) from ⟨_,rfl⟩]
      cases bad
  choose r hr using m
  have eq (n i) : bits e (G (r n)) (σ i) = bits d (F n) i := by rw [hr];simp
  have ir : Function.Injective r := by
    intro n j a
    apply Option.some.inj
    apply h.1
    funext i
    change bits d (F n) i = bits d (F j) i
    rw [← eq,← eq,a]
  exact ⟨Equiv.ofBijective r ⟨ir,ir.surjective_of_finite (Equiv.refl N)⟩,eq⟩

theorem deleted_congruent {F G : N → Frame} (h : Deleted F) (k : Deleted G) :
    Congruent (pts F) (pts G) := by
  obtain ⟨hf,E,d,w,u,s,_⟩ := h
  obtain ⟨hg,D,e,b,y,c,_⟩ := k
  obtain ⟨U,σ,hu⟩ := match_frame d e
  obtain ⟨ρ,z⟩ := bits_match σ (enumerate_faces hf u w s) (enumerate_faces hg y b c)
  choose f a using fun n => signed_order u (w n)
  choose g l using fun n => signed_order y (b n)
  refine ⟨U,ρ,fun n => ((f n).symm.trans σ).trans (g (ρ n)),fun n j => ?_⟩
  obtain ⟨i,rfl⟩ := (f n).surjective j
  simp only [pts,Equiv.trans_apply,Equiv.symm_apply_apply,a,l,pick,z]
  split
  · exact hu i
  · change U.val *ᵥ -(d i).ofLp = -(e (σ i)).ofLp
    rw [mulVec_neg,hu]

end Seven.Eight
