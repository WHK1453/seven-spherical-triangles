import Seven.Parity
noncomputable section
namespace Seven.Parity

def det (x y z : V) := x 0*(y 1*z 2-y 2*z 1) + x 1*(y 2*z 0-y 0*z 2) + x 2*(y 0*z 1-y 1*z 0)
def pos (t : ℝ) : Bool := decide (0 < t)
def sg (x y z : V) := pos (det x y z)

theorem cyc (x y z : V) : det y z x = det x y z := by unfold det; ring
theorem sw (x y z : V) : det x z y = -det x y z := by unfold det; ring

theorem rev {x y z : V} (h : det x y z ≠ 0) : sg x z y = !sg x y z := by
  simp [sg,pos,sw x y z,lt_iff_le_and_ne]
  grind

theorem rel (q a b c d : V) :
    det q a b * det q c d + det q a d * det q b c = det q a c * det q b d := by
  unfold det
  ring

theorem mulbit {a b : ℝ} (h : a ≠ 0) (k : b ≠ 0) :
    (pos a ^^ pos b) = pos (-(a*b)) := by
  rcases h.lt_or_gt with h|h <;> rcases k.lt_or_gt with k|k
  · simp [pos,h.not_gt,k.not_gt,(mul_pos_of_neg_of_neg h k).not_gt]
  · simp [pos,h.not_gt,k,mul_neg_of_neg_of_pos h k]
  · simp [pos,h,k.not_gt,mul_neg_of_pos_of_neg h k]
  · simp [pos,h,k,(mul_pos h k).not_gt]

theorem law {q a b c d : V}
    (x : det q a b ≠ 0) (y : det q a c ≠ 0) (z : det q a d ≠ 0)
    (u : det q b c ≠ 0) (v : det q b d ≠ 0) (w : det q c d ≠ 0) :
    gp (sg q a b) (sg q a c) (sg q a d) (sg q b c) (sg q b d) (sg q c d) := by
  unfold gp sg
  rw [mulbit x w,mulbit y v,mulbit z u,← rel q a b c d]
  simp [pos]
  grind

def Apart (a b c d : V) := ∀ s t u v : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ u → 0 ≤ v →
  0 < s+t → 0 < u+v → s • a + t • b ≠ u • c + v • d

theorem lin (a b c d : V) :
    det b c d • a + (-det a c d) • b = (-det a b d) • c + det a b c • d := by
  ext i
  fin_cases i <;> simp [det] <;> ring

theorem nocross {a b c d : V} (h : Apart a b c d)
    (x : det a b c ≠ 0) :
    cross (sg a b c) (sg a b d) (sg a c d) (sg b c d) = false := by
  have e := lin a b c d
  by_contra! g
  simp [cross,sg,pos] at g
  rcases x.lt_or_gt with hx|hx
  · have f := congrArg (fun v : V => -v) e
    simp only [neg_add,← neg_smul,neg_neg] at f
    exact h _ _ _ _ (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) f
  · exact h _ _ _ _ (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) e

theorem rot (a b c : V) : sg b c a = sg a b c := by rw [sg,sg,cyc a b c]
theorem flip {a b c : V} (h : det a b c ≠ 0) : sg b a c = !sg a b c := by
  rw [← rot b a c,rev h]

end Seven.Parity
