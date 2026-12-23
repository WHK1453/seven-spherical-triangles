import Seven.Motion
import Seven.Review8
noncomputable section
namespace Seven.Eight

def IndependentNorth : Prop :=
  ∀ (F : N → Frame) (q : S) (l : Four) (i j k : N) (v : ℝ → V),
    Full (pts F) q l → (∀ t u, t ≠ u → Sep (F (l t)) (F (l u))) →
    Rest l i j k → Compass (-q.val) v →
    (Packing F ↔ Forms (-q.val) v (F i) (F j) (F k))

def Reorientation : Prop :=
  ∀ F G : N → Frame, Packing F → ¬ Strong (pts F) → Packing G →
    ∀ T : V ≃ V, (∀ n j, G n j = T (F n j)) → ¬ Strong (pts G)

def SouthVertex : Prop :=
  ∀ (F : N → Frame) (p : V) (l : Four), Cap F p l → Deleted F →
    ∀ n, n ∉ Set.range l → Vertex (F n) (-p)

def AxisLimit : Prop :=
  ∀ (F G : N → Frame) (p : V) (l : Four) (k : N),
    Cap F p l → k ∉ Set.range l → ¬ Vertex (F k) (-p) →
    Packing G → (∀ t, G (l t) = F (l t)) →
    ∀ T : V ≃ V, T (-p) = -p → (∀ j, G k j = T (F k j)) → ¬ Deleted G

def ExactExample : Prop :=
  ∀ (p : V) (v : ℝ → V), Compass p v →
    ∃ (F : N → Frame) (w : ℝ → V), Slant F p first 4 5 6 (v 1) w (1/2) ∧
      w 0 = v 0 ∧ (∀ t, ¬Vertex (F (first t)) (v 1)) ∧
      Wheel (F 0) p v (1/2) ∧ Wheel (F 1) p v (3/2) ∧
      Wheel (F 2) p v (5/2) ∧ Wheel (F 3) p v (7/2) ∧ ¬Rigid F

def AllParameters : Prop :=
  ∀ (p : V) (v : ℝ → V), Compass p v →
  (∀ o u w z : ℝ, 0 ≤ u → 0 ≤ w → 0 ≤ z → u+w+z = 1 →
    ∃ a b c, Trio p a b c ∧ Wheel a p v o ∧ Wheel b p v (o+1+u) ∧ Wheel c p v (o+2+u+w)) ∧
  (∀ s : ℝ, 0 < s → s < 1 →
    ∃ a b c w, Trio p a b c ∧ Hinged p a b (v 1) w ∧ w 0 = v 0 ∧
      Wheel c (-(v 1)) w s ∧ ¬ Vertex c p)

def AllMotions : Prop :=
  ∀ X : Points, Arrangement X (sSup Angles) → ∀ q l, Full X q l → Timed X q l

theorem complete_result :
    Seven.MainTheorem ∧ SectionEight ∧ IndependentNorth ∧ Reorientation ∧
    SouthVertex ∧ AxisLimit ∧ ExactExample ∧ AllParameters ∧ AllMotions :=
  ⟨full_result.1,full_result.2,
    fun _ _ _ _ _ _ _ h d r g => north_alone h d r g,
    fun _ _ h k b => no_reorientation h k b,
    fun _ _ _ => deleted_south,
    fun _ _ _ _ _ h o m b => axial_obstruction h o m b,
    fun _ _ => exact_counter_model,
    fun _ _ g => ⟨any_gaps g,any_tilt g⟩,
    fun _ h _ _ => timed_motion h⟩

end Seven.Eight
