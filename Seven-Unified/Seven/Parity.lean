import Seven.Grid
namespace Seven.Parity

def sec (a b c : Bool) := (a == b) && (b != c)
def gp (a b c d e f : Bool) := ((a ^^ f) != (c ^^ d)) || ((a ^^ f) == (b ^^ e))
def cross (a b c d : Bool) := (a == d) && (d != b) && (b == c)
def face (a b c d : Bool) := sec a b c && (a == d)
def side (a b c d : Bool) := sec a b c && (a != d)

set_option maxHeartbeats 4000000 in
theorem table : ∀ x y z u v w a b c d : Bool,
    gp x y z u v w →
    gp (!x) (!y) (!z) a b c →
    gp x (!u) (!v) (!a) (!b) d →
    gp y u (!w) a (!c) (!d) →
    gp z v w b c d →
    cross a b c d =
    (face x y u a ^^ face x z v b ^^ side w (!y) (!z) c ^^ side w (!u) (!v) d) := by
  decide +kernel

theorem tri : ∀ x y z u v w : Bool, gp x y z u v w →
    (sec y z w ^^ sec x z v ^^ sec u v w) = sec x (!y) (!u) := by
  decide +kernel

theorem pair : ∀ x y z : Bool,
    (sec x y z ^^ sec y x (!z)) = (x == y) := by decide

theorem turn : ∀ a b c : Bool, (face a b c true ^^ side a b c true) = sec a b c := by decide
theorem turn' : ∀ a b c d : Bool, (face a b c d ^^ side a b c d) = sec a b c := by decide

theorem cancel (a b : Bool) : (a ^^ (a ^^ b)) = b := by cases a <;> cases b <;> rfl
macro "parity_simp" : tactic =>
  `(tactic| simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm,
      Bool.false_xor,Bool.xor_false,Bool.xor_self,cancel])

end Seven.Parity
