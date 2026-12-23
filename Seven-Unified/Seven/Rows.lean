import Seven.Link
noncomputable section
namespace Seven.Parity
open Node

def Clear (z : Node → V) (i j k l : I) :=
  Apart (z (R i)) (z (M i j)) (z (R k)) (z (M k l)) ∧
  Apart (z (R i)) (z (M i j)) (z (M k l)) (z (B l)) ∧
  Apart (z (M i j)) (z (B j)) (z (R k)) (z (M k l)) ∧
  Apart (z (M i j)) (z (B j)) (z (M k l)) (z (B l))

def Drawing (z : Node → V) := ∀ i j k l, i ≠ k → j ≠ l → Clear z i j k l

def path (f : Node → Node → Node → Bool) (i j : I) (x : Node) :=
  f (R i) (M i j) x ^^ f (M i j) (B j) x

def row (f : Node → Node → Node → Bool) (i : I) :=
  path f i 0 (B 1) ^^ path f i 0 (B 2) ^^ path f i 1 (B 0) ^^
  path f i 1 (B 2) ^^ path f i 2 (B 0) ^^ path f i 2 (B 1)

theorem acc {a b : Bool} (ha : a = false) (hb : b = false) : (a ^^ b) = false := by
  rw [ha,hb,Bool.xor_false]

variable {z : Node → V}

theorem GP.edges (g : GP z) (h : Drawing z) (i k j l : I) (ik : i ≠ k) (jl : j ≠ l) :
    (path (T z) i j (R k) ^^ path (T z) i j (B l) ^^
    path (U z) k l (R i) ^^ path (U z) k l (B j)) = false := by
  obtain ⟨p,q,r,s⟩ := h i j k l ik jl
  have hp := g.unlink (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) p
  have hq := g.unlink (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) q
  have hr := g.unlink (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) r
  have hs := g.unlink (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) s
  have e := acc (acc hp hq) (acc hr hs)
  unfold path
  simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm,cancel] at e ⊢
  exact e

theorem shuffle {a0 a1 a2 b0 b1 b2 p01 p02 p10 p12 p20 p21 q01 q02 q10 q12 q20 q21 : Bool}
    (e01 : (a0 ^^ p01 ^^ b1 ^^ q10) = false)
    (e02 : (a0 ^^ p02 ^^ b2 ^^ q20) = false)
    (e10 : (a1 ^^ p10 ^^ b0 ^^ q01) = false)
    (e12 : (a1 ^^ p12 ^^ b2 ^^ q21) = false)
    (e20 : (a2 ^^ p20 ^^ b0 ^^ q02) = false)
    (e21 : (a2 ^^ p21 ^^ b1 ^^ q12) = false) :
    (p01 ^^ p02 ^^ p10 ^^ p12 ^^ p20 ^^ p21) = (q01 ^^ q02 ^^ q10 ^^ q12 ^^ q20 ^^ q21) := by
  have f := acc (acc e01 e02) (acc (acc e10 e12) (acc e20 e21))
  apply (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide)
  simp only [Bool.xor_left_comm,Bool.xor_comm,cancel] at f ⊢
  exact f


theorem GP.rows (g : GP z) (h : Drawing z) {i k : I} (ik : i ≠ k) :
    row (T z) i = row (U z) k := by
  have e := g.edges h i k
  exact shuffle (e 0 1 ik (by decide))
    (e 0 2 ik (by decide))
    (e 1 0 ik (by decide))
    (e 1 2 ik (by decide))
    (e 2 0 ik (by decide))
    (e 2 1 ik (by decide))

def K (z : Node → V) (i j : I) := sec (sg (z Q) (z (R i)) (z (M i j)))
  (sg (z Q) (z (M i j)) (z (B j))) (sg (z Q) (z (R i)) (z (B j)))

theorem GP.bend (g : GP z) (i j l : I) (jl : j ≠ l) :
    (path (T z) i j (B l) ^^ path (U z) i j (B l)) =
    (S z (R i) (B j) (B l) ^^ K z i j) := by
  have h := law (g Q (R i) (M i j) (by simp) (by simp) (by simp))
    (g Q (R i) (B j) (by simp) (by simp) (by simp))
    (g Q (R i) (B l) (by simp) (by simp) (by simp))
    (g Q (M i j) (B j) (by simp) (by simp) (by simp))
    (g Q (M i j) (B l) (by simp) (by simp) (by simp))
    (g Q (B j) (B l) (by simp) (by simp) (by simp [jl]))
  have hh := tri _ _ _ _ _ _ h
  unfold path T U S K
  rw [show ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d)) by decide,
      turn',turn']
  have k : ∀ a b c : Bool, sec a (!b) (!c) = sec a c b := by decide
  rw [k] at hh
  exact (show ∀ a b c d : Bool, (a ^^ b ^^ c) = d → (b ^^ c) = (a ^^ d) by decide) _ _ _ _ hh

end Seven.Parity
