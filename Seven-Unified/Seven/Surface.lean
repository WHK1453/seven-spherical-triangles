import Seven.Example
import Seven.Freedom
noncomputable section
open Classical RealInnerProductSpace Real
namespace Seven.Eight
variable {a b c : Frame} {p x y z : V} {v : ℝ → V} {s t : ℝ}
variable {F : N → Frame} {l : Four} {i j k : N}

abbrev Points := N → I → V
def pts (F : N → Frame) : Points := fun n => ⇑(F n)
def Full (X : Points) (p : S) (l : Four) :=
  ∀ z : S, 0 ≤ ⟪p.val,z.val⟫ ↔ ∃ i, z ∈ Triangle (X (l i))

def Opposite (X : Points) (p : S) (l : Four) :=
  ∀ n, n ∉ Set.range l → ∀ z ∈ Triangle (X n), ⟪p.val,z.val⟫ ≤ 0

def Shared (X : Points) (l : Four) :=
  ∃ z : S, ∀ n, n ∉ Set.range l → ∃ j, X n j = z.val

def Strong (X : Points) := ∃ p l, Full X p l ∧ Shared X l

theorem realize (h : Packing F) : Arrangement (pts F) (sSup Angles) := by
  rw [optimal_angle]
  exact arrangement_iff.mpr ⟨0,octant_triangles F h,by simp [Angle]⟩

theorem get_frames {X : Points} (h : Arrangement X (sSup Angles)) :
    ∃ F : N → Frame, Packing F ∧ pts F = X := by
  obtain ⟨q,t,e⟩ := arrangement_iff.mp h
  obtain ⟨f,hf,hx⟩ := equality_frames t (e.trans optimal_angle)
  exact ⟨f,hf,funext hx⟩

theorem cap_iff (hp : Packing F) (q : S) (l : Four) :
    Full (pts F) q l ↔ Cap F q.val l := by
  constructor
  · intro h
    apply cap_of_contained hp q.property
    intro t j
    rw [real_inner_comm]
    let z : S := ⟨F (l t) j,(F (l t)).norm_eq_one j⟩
    apply (h z).mpr
    refine ⟨t,?_⟩
    change F (l t) j ∈ Hull (F (l t))
    rw [hull_frame];exact vertex_closed _ _
  · intro h z
    simpa only [pts,Triangle,Set.mem_preimage,hull_frame] using covers h.pack h.north z.val

theorem opposite {q : S} (h : Cap F q.val l) : Opposite (pts F) q l := by
  intro n hn z hz
  have u := acute (h.south hn) (show z.val ∈ Closed (F n) from by
    change z.val ∈ Hull (F n) at hz; rwa [hull_frame] at hz)
  rwa [inner_neg_left,neg_nonneg] at u

theorem strong_iff (hp : Packing F) : Strong (pts F) ↔ Rigid F := by
  constructor
  · rintro ⟨p,l,f,z,k⟩
    exact ⟨p.val,l,(cap_iff hp p l).mp f,z.val,k⟩
  · rintro ⟨p,l,f,z,k⟩
    obtain ⟨i,j,a,r⟩ := rest_exists l
    exact ⟨⟨p,f.unit⟩,l,(cap_iff hp _ _).mpr f,⟨z,pole_unit (k i r.outside)⟩,k⟩

theorem rigidity_counterexample : ∃ X : Points, Arrangement X (sSup Angles) ∧
    SphericalTiles X ∧ ¬Strong X := by
  obtain ⟨F,h,k⟩ := example_exists
  exact ⟨pts F,realize h,hass_schlafly_5_12.2.2 _ (realize h),mt (strong_iff h).mp k⟩

def Common (X : Points) (l : Four) (z : S) :=
  ∀ n, n ∉ Set.range l → z ∈ Triangle (X n)

def ContainsRest (X : Points) (l : Four) (z : S) :=
  ∀ n, n ∉ Set.range l → ∀ w ∈ Triangle (X n), 0 ≤ ⟪z.val,w.val⟫

theorem both_unique {X : Points} {q : S} (h : Arrangement X (sSup Angles))
    (f : Full X q l) (z : S) :
    (Common X l z ↔ z.val = -q.val) ∧ (ContainsRest X l z ↔ z.val = -q.val) := by
  obtain ⟨F,hp,rfl⟩ := get_frames h
  obtain ⟨i,j,k,r⟩ := rest_exists l
  have c := (cap_iff hp q l).mp f
  have t := c.trio r
  have common : Common (pts F) l z ↔ z.val = -q.val := by
    simp only [Common,pts,Triangle,Set.mem_preimage,hull_frame]
    exact ⟨fun u => t.unique z.property (u _ r.outside) (u _ r.rot.outside)
      (u _ r.rot.rot.outside),fun e n hn => by rw [e]; exact c.south hn⟩
  refine ⟨common,?_,?_⟩
  · intro u
    apply common.mp
    intro n hn
    change z.val ∈ Hull (F n)
    rw [hull_frame]
    intro i
    rw [real_inner_comm]
    apply u n hn ⟨F n i,(F n).norm_eq_one i⟩
    change F n i ∈ Hull (F n)
    rw [hull_frame];exact vertex_closed _ _
  · intro e n hn w hw
    rw [e,inner_neg_left,neg_nonneg]
    exact opposite c n hn w hw

def Octahedral (X : Points) := ∃ F, pts F = X ∧ Deleted F

def Deforms (X : Points) (q : S) (l : Four) :=
  ∃ Y : ℝ → Points, Y 0 = X ∧ Continuous Y ∧
  (∀ t i, Y t (l i) = X (l i)) ∧
  (∀ t ∈ Set.Icc (0:ℝ) 1, Arrangement (Y t) (sSup Angles) ∧ Full (Y t) q l ∧
    Opposite (Y t) q l) ∧ Octahedral (Y 1)

theorem deformation {X : Points} {q : S} (h : Arrangement X (sSup Angles))
    (f : Full X q l) : Deforms X q l := by
  obtain ⟨F,hp,rfl⟩ := get_frames h
  obtain ⟨G,e,d,w,k,u⟩ := deform_cap ((cap_iff hp q l).mp f)
  refine ⟨fun t => pts (G t),congrArg pts e,continuous_pi fun n => continuous_pi fun i => d n i,
    fun t i => ?_,?_,G 1,rfl,u⟩
  · exact congrArg (fun b : Frame => ⇑b) (w t i)
  · intro t ht
    have c := k t ht
    exact ⟨realize c.pack,(cap_iff c.pack _ _).mpr c,opposite c⟩

end Seven.Eight
