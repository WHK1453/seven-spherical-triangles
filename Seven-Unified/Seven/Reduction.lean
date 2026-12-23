import Seven.Grid
import Seven.Types
import Seven.Opposite

noncomputable section
namespace Seven

def Layout (F : N → Frame) (a b u d : ℕ) : ℕ → Prop
  | 0 => Nonempty (Uncut.Chart a b u d)
  | t+1 => Nonempty (Crossing.Chart F a b u d t)

def ChartRealization : Prop :=
  ∀ (F : N → Frame) (p : V), Packing F → ‖p‖ = 1 → Typed F p →
    2 ≤ (poles F p).card → 1 ≤ (poles F (-p)).card →
    (poles F (-p)).card ≤ (poles F p).card → (poles F p).card ≤ 3 →
    Layout F (poles F p).card (poles F (-p)).card (north F p).card
      (south F p).card (crossers F p).card

theorem four_of_layout {F : N → Frame} {a b u d c : ℕ} (h : Layout F a b u d c)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (le : b ≤ a) (ma : a ≤ 3)
    (tot : a+b+u+d+c = 7) : HasFour F := by
  cases c with
  | zero =>
    obtain ⟨s⟩ := h
    exact (Uncut.no_uncut s tot ha hb ma (le.trans ma)).elim
  | succ t =>
    obtain ⟨s⟩ := h
    cases t with
    | zero => exact Crossing.singleC s ha hb ma (le.trans ma) tot
    | succ k => exact Crossing.doubleC s ha hb (by omega) le (by omega)

theorem four_of_incidence (r : ChartRealization) {F : N → Frame} (hp : Packing F)
    (h : Incidence F) : HasFour F := by
  obtain ⟨p,hu,ha,hb,le⟩ := axis h
  by_cases h4 : 4 ≤ (poles F p).card
  · exact many h4
  have ma : (poles F p).card ≤ 3 := by omega
  have hc := classify hp hu (by omega) hb
  exact four_of_layout (r F p hp hu hc ha hb le ma) ha hb le ma (total F p)

theorem optimal_angle_of_grid (g : GridObstruction) :
    IsGreatest {θ | Achievable θ} (Real.pi / 2) :=
  maximum_of_incidence (incidence_of_grid g)

theorem equality_of_grid_and_charts (g : GridObstruction) (r : ChartRealization)
    {v : N → I → V} {q : ℝ} (h : TriPack v q) (he : Angle q = Real.pi / 2) :
    ∃ F : N → Frame, (∀ i, ⇑(F i) = v i) ∧ Tiles F := by
  obtain ⟨F,hp,hv⟩ := equality_frames h he
  exact ⟨F,hv,tiling hp (four_of_incidence r hp (incidence_of_grid g F hp))⟩

end Seven
