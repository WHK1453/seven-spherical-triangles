import Seven.Octants

namespace Seven.Chart

inductive S where
  | n | z | p
deriving DecidableEq

def allS (f : S → Bool) := f .n && f .z && f .p
def allR (f : (I → S) → Bool) := allS (fun a => allS (fun b => allS
  (fun c => f ![a,b,c])))
def every (f : I → Bool) := f 0 && f 1 && f 2
def someI (f : I → Bool) := f 0 || f 1 || f 2
def bal (v : I → S) := someI (fun i => v i == .p) && someI (fun i => v i != .p)
def rich (v : I → S) := every (fun i => v i != .n) ||
  someI (fun i => someI (fun j => i != j && v i == .p && v j == .p))
def orth (x y : I → S) := (someI (fun i =>
  (x i == .n && y i == .p) || (x i == .p && y i == .n))) ==
  someI (fun i => (x i == .n && y i == .n) || (x i == .p && y i == .p))
def side (m : I → I → S) := every (fun i => bal (m i)) &&
  (orth (m 0) (m 1) && orth (m 0) (m 2) && orth (m 1) (m 2))
def tr (m : I → I → S) (i j : I) := m j i
def hit (m : I → I → S) (i : I) :=
  someI fun j => m i j != .p &&
    (every fun k => k == i || m k j != .n) &&
    (m i j == .z || every fun k => k == j || m i k != .n)
def test (m : I → I → S) :=
  !(side m && side (tr m) &&
    (someI (fun i => rich (m i)) || someI (fun i => rich (tr m i)))) ||
  every (hit m)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem verified : allR (fun a => !bal a || allR (fun b => !(bal b && orth a b) ||
    allR (fun c => test ![a,b,c]))) = true := by decide +kernel

theorem allS_iff (f : S → Bool) : allS f ↔ ∀ i, f i := by
  simp only [allS, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩ i
    cases i <;> assumption
  · exact fun h => ⟨⟨h _,h _⟩,h _⟩

theorem vec {α : Type} (x : I → α) : ![x 0,x 1,x 2] = x := by
  funext i
  fin_cases i <;> rfl

theorem allR_to {f : (I → S) → Bool} (h : allR f) (x : I → S) : f x := by
  unfold allR at h
  simp only [allS_iff] at h
  simpa only [vec] using h (x 0) (x 1) (x 2)

theorem every_iff (f : I → Bool) : every f ↔ ∀ i, f i := by
  simp only [every, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩ i
    fin_cases i <;> assumption
  · exact fun h => ⟨⟨h _,h _⟩,h _⟩

theorem some_iff (f : I → Bool) : someI f ↔ ∃ i, f i := by
  simp only [someI, Bool.or_eq_true]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨i,h⟩
    fin_cases i
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

theorem solve (m : I → I → S) (h : side m) (k : side (tr m))
    (r : someI (fun i => rich (m i)) || someI (fun i => rich (tr m i))) :
    ∀ i, hit m i := by
  have t := h
  simp only [side, Bool.and_eq_true, every_iff] at t
  have a := allR_to verified (m 0)
  simp only [t.1 0, Bool.not_true, Bool.false_or] at a
  have b := allR_to a (m 1)
  simp only [t.1 1, t.2.1, Bool.and_self, Bool.not_true, Bool.false_or] at b
  have c := allR_to b (m 2)
  rw [vec] at c
  simpa only [test, h, k, r, Bool.and_self, Bool.not_true, Bool.false_or,
    every_iff] using c

end Seven.Chart
