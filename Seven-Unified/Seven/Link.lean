import Seven.Det
noncomputable section
namespace Seven.Parity
inductive Node where
  | Q
  | R (i : I)
  | B (j : I)
  | M (i j : I)
deriving DecidableEq, Fintype
open Node

def GP (z : Node → V) := ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (z i) (z j) (z k) ≠ 0
def T (z : Node → V) (a b c : Node) := face (sg (z Q) (z a) (z b)) (sg (z Q) (z a) (z c))
    (sg (z Q) (z b) (z c)) (sg (z a) (z b) (z c))
def U (z : Node → V) (a b c : Node) := side (sg (z Q) (z a) (z b)) (sg (z Q) (z a) (z c))
    (sg (z Q) (z b) (z c)) (sg (z a) (z b) (z c))
def S (z : Node → V) (a b c : Node) := sec (sg (z Q) (z a) (z b)) (sg (z Q) (z a) (z c))
    (sg (z Q) (z b) (z c))

variable {z : Node → V}
theorem GP.unlink (g : GP z) {a b c d : Node}
    (qa : Q ≠ a) (qb : Q ≠ b) (qc : Q ≠ c) (qd : Q ≠ d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (h : Apart (z a) (z b) (z c) (z d)) :
    (T z a b c ^^ T z a b d ^^ U z c d a ^^ U z c d b) = false := by
  have hQ := law (g Q a b qa qb ab)
    (g Q a c qa qc ac)
    (g Q a d qa qd ad)
    (g Q b c qb qc bc)
    (g Q b d qb qd bd)
    (g Q c d qc qd cd)
  have ha := law (g a Q b (Ne.symm qa) ab qb)
    (g a Q c (Ne.symm qa) ac qc)
    (g a Q d (Ne.symm qa) ad qd)
    (g a b c ab ac bc)
    (g a b d ab ad bd)
    (g a c d ac ad cd)
  rw [flip (g Q a b qa qb ab),
    flip (g Q a c qa qc ac),
    flip (g Q a d qa qd ad)] at ha
  have hb := law (g b Q a (Ne.symm qb) (Ne.symm ab) qa)
    (g b Q c (Ne.symm qb) bc qc)
    (g b Q d (Ne.symm qb) bd qd)
    (g b a c (Ne.symm ab) bc ac)
    (g b a d (Ne.symm ab) bd ad)
    (g b c d bc bd cd)
  rw [← rot (z b) (z Q) (z a),
    flip (g Q b c qb qc bc),
    flip (g Q b d qb qd bd),
    flip (g a b c ab ac bc),
    flip (g a b d ab ad bd)] at hb
  have hc := law (g c Q a (Ne.symm qc) (Ne.symm ac) qa)
    (g c Q b (Ne.symm qc) (Ne.symm bc) qb)
    (g c Q d (Ne.symm qc) cd qd)
    (g c a b (Ne.symm ac) (Ne.symm bc) ab)
    (g c a d (Ne.symm ac) cd ad)
    (g c b d (Ne.symm bc) cd bd)
  rw [← rot (z c) (z Q) (z a),
    ← rot (z c) (z Q) (z b),
    flip (g Q c d qc qd cd),
    ← rot (z c) (z a) (z b),
    flip (g a c d ac ad cd),
    flip (g b c d bc bd cd)] at hc
  have hd := law (g d Q a (Ne.symm qd) (Ne.symm ad) qa)
    (g d Q b (Ne.symm qd) (Ne.symm bd) qb)
    (g d Q c (Ne.symm qd) (Ne.symm cd) qc)
    (g d a b (Ne.symm ad) (Ne.symm bd) ab)
    (g d a c (Ne.symm ad) (Ne.symm cd) ac)
    (g d b c (Ne.symm bd) (Ne.symm cd) bc)
  rw [← rot (z d) (z Q) (z a),
    ← rot (z d) (z Q) (z b),
    ← rot (z d) (z Q) (z c),
    ← rot (z d) (z a) (z b),
    ← rot (z d) (z a) (z c),
    ← rot (z d) (z b) (z c)] at hd
  have key := table _ _ _ _ _ _ _ _ _ _ hQ ha hb hc hd
  unfold T U
  rw [rev (g Q a c qa qc ac),rev (g Q a d qa qd ad),rev (g Q b c qb qc bc),
    rev (g Q b d qb qd bd),rot (z a) (z c) (z d),rot (z b) (z c) (z d)]
  exact key.symm.trans (nocross h (g a b c ab ac bc))

end Seven.Parity
