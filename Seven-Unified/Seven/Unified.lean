import Seven.Moduli
import Seven.Relative
noncomputable section
namespace Seven.Eight

def FixedLabels : Prop :=
  ∀ (A : Track) (x : ℝ → V), Tracks A → Continuous x →
    (∀ t ∈ UnitTime, Vertex (A t) (x t)) → ∃ j, ∀ t ∈ UnitTime, A t j = x t

def UniqueRotations : Prop :=
  ∀ (G : ℝ → N → Frame) (l : Four) (R S : ℝ → N → SO3),
    Rotates G l R → Rotates G l S → R = S

def ExactStarts : Prop :=
  ∀ (p : V) (v : ℝ → V) (A B C : Track), OrderedRun p v A B C →
    ∃ s a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 ∧
    ∀ r ∈ UnitTime,
      Wheel (A (r/2)) p v s ∧
      Wheel (B (r/2)) p v (s+1+(1-r)*a) ∧
      Wheel (C (r/2)) p v (s+2+(1-r)*(a+b)) ∧
      Wheel (A ((1+r)/2)) p v ((1-r)*s) ∧
      Wheel (B ((1+r)/2)) p v ((1-r)*s+1) ∧
      Wheel (C ((1+r)/2)) p v ((1-r)*s+2)

def EveryTurn : Prop :=
  ∀ (G : ℝ → N → Frame) (p : V) (l : Four) (R : ℝ → N → SO3),
    Continuous (fun t => pts (G t)) → Clock G p l → Rotates G l R → SharedTurn G p l R

def Synchronized (X : Points) (q : S) (l : Four) :=
  ∃ (G : ℝ → N → Frame) (R : ℝ → N → SO3),
    pts (G 0) = X ∧ Continuous (fun t => pts (G t)) ∧
    (∀ t o, pts (G t) (l o) = X (l o)) ∧
    (∀ t ∈ UnitTime, Arrangement (pts (G t)) (sSup Angles) ∧
      Full (pts (G t)) q l ∧ Opposite (pts (G t)) q l) ∧
    Deleted (G 1) ∧ Clock G q.val l ∧ Rotates G l R ∧ SharedTurn G q.val l R

theorem synchronized_iff (X : Points) (q : S) (l : Four) :
    Synchronized X q l ↔ Timed X q l := by
  constructor
  · rintro ⟨G,R,e,d,u,f,b,k,h,_⟩
    exact ⟨G,R,e,d,u,f,b,k,h⟩
  · rintro ⟨G,R,e,d,u,f,b,k,h⟩
    exact ⟨G,R,e,d,u,f,b,k,h,shared_turn d k h⟩

def AllSynchronized : Prop :=
  ∀ X : Points, Arrangement X (sSup Angles) → ∀ q l, Full X q l → Synchronized X q l

theorem unified_result :
    Seven.MainTheorem ∧ SectionEight ∧ IndependentNorth ∧ Reorientation ∧
    SouthVertex ∧ AxisLimit ∧ ExactExample ∧ AllParameters ∧ AllMotions ∧
    FixedLabels ∧ UniqueRotations ∧ ExactStarts ∧ EveryTurn ∧ AllSynchronized ∧
    PathConnectedSpace Moduli := by
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := complete_result
  exact ⟨a,b,c,d,e,f,g,h,i,
    fun _ _ ca cx hx => Audit.fixed_label ca cx hx,
    fun _ _ _ _ => Audit.unique_rotation,
    fun _ _ _ _ _ => Audit.exact_starts,
    fun _ _ _ _ => shared_turn,
    fun X u q l v => (synchronized_iff X q l).mpr (i X u q l v),
    moduli_path_connected⟩

end Seven.Eight
