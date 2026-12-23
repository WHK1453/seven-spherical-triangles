import Seven.Surface
noncomputable section
open Classical RealInnerProductSpace Real
namespace Seven.Eight
variable {a b c : Frame} {p x y z : V} {v : ℝ → V} {s t : ℝ}
variable {F : N → Frame} {l : Four} {i j k : N}

theorem Slant.poles (d : Slant F p l i j k y v s) (x : V) :
    (∃ m, Cap F x m) ↔ x = p ∨ (x = y ∧ ∃ t, Vertex (F (l t)) y) := by
  constructor
  · rintro ⟨m,h⟩
    by_cases e : x = p
    · exact .inl e
    have f := d.only h e
    exact .inr ⟨f,f ▸ d.cap.meets h⟩
  · rintro (rfl|⟨rfl,e⟩)
    · exact ⟨_,d.cap⟩
    · obtain ⟨m,u,_⟩ := d.switch e
      exact ⟨m,u⟩

def SwitchCriterion (F : N → Frame) (p : V) (l : Four) (i j k : N) :=
  ∀ y v s, Slant F p l i j k y v s →
    (∀ x, (∃ m, Cap F x m) ↔ x = p ∨ (x = y ∧ ∃ t, Vertex (F (l t)) y)) ∧
    (Strong (pts F) ↔ ∃ t, Vertex (F (l t)) y) ∧
    ((∃ t, Vertex (F (l t)) y) →
      ∃ m, Cap F y m ∧ ∀ n, n ∉ Set.range m → Vertex (F n) (-y))

theorem switch_criterion : SwitchCriterion F p l i j k :=
  fun _ _ _ d => ⟨d.poles,(strong_iff d.cap.pack).trans d.rigid_iff,d.switch⟩

def ThreeCases (p : V) (a b c : Frame) :=
  (Vertex a p ∧ Vertex b p ∧ Vertex c p) ∨
  (Vertex a p ∧ Vertex b p ∧ ¬Vertex c p ∧ ∃ t, EdgeAt c p t) ∨
  (Vertex b p ∧ Vertex c p ∧ ¬Vertex a p ∧ ∃ t, EdgeAt a p t) ∨
  (Vertex c p ∧ Vertex a p ∧ ¬Vertex b p ∧ ∃ t, EdgeAt b p t)

theorem case_split (h : Trio p a b c) : ThreeCases p a b c := by
  by_cases hc : Vertex c p
  · by_cases ha : Vertex a p
    · by_cases hb : Vertex b p
      · exact .inl ⟨ha,hb,hc⟩
      exact .inr (.inr (.inr (tilt_of h.rot.rot hb).edge))
    exact .inr (.inr (.inl (tilt_of h.rot ha).edge))
  exact .inr (.inl (tilt_of h hc).edge)

def Classified (X : Points) (q : S) (l : Four) :=
  ∃ F, pts F = X ∧ Cap F q.val l ∧
    (∃ i j k, Rest l i j k) ∧ (∃ v, Compass (-q.val) v) ∧
    ∀ i j k, Rest l i j k →
      ThreeCases (-q.val) (F i) (F j) (F k) ∧ SwitchCriterion F q.val l i j k ∧
      ∀ v, Compass (-q.val) v →
        Forms (-q.val) v (F i) (F j) (F k) ∧
        ∀ a b c, Cap (paste F i j k a b c) q.val l ↔ Forms (-q.val) v a b c

theorem complete_classification {X : Points} {q : S} (h : Arrangement X (sSup Angles))
    (f : Full X q l) : Classified X q l := by
  obtain ⟨F,hp,rfl⟩ := get_frames h
  have cap := (cap_iff hp q l).mp f
  obtain ⟨v,g,_⟩ := cap.grid
  refine ⟨F,rfl,cap,rest_exists l,⟨v,g.neg⟩,?_⟩
  intro i j k r
  refine ⟨case_split (cap.trio r),switch_criterion,?_⟩
  intro w hw
  exact ⟨(classification hw).mp (cap.trio r),fun _ _ _ => arbitrary_replacement cap r hw⟩

def SectionEight : Prop :=
  (∀ X : Points, Arrangement X (sSup Angles) →
    (∃ q l, Full X q l) ∧
    ∀ q l, Full X q l →
      (∀ z, (Common X l z ↔ z.val = -q.val) ∧ (ContainsRest X l z ↔ z.val = -q.val)) ∧
      Classified X q l ∧ Deforms X q l) ∧
  ∃ X : Points, Arrangement X (sSup Angles) ∧ SphericalTiles X ∧ ¬Strong X

theorem section_eight : SectionEight := by
  refine ⟨?_,rigidity_counterexample⟩
  intro X h
  obtain ⟨q,l,_,f,_⟩ := hass_schlafly_5_12.2.2 X h
  exact ⟨⟨q,l,f⟩,fun _ _ t => ⟨both_unique h t,complete_classification h t,deformation h t⟩⟩

theorem full_result : Seven.MainTheorem ∧ SectionEight :=
  ⟨hass_schlafly_5_12,section_eight⟩

end Seven.Eight
