import Seven.NoCross

namespace Seven.Crossing

def Split (x y : ℝ) := x + 1 ≤ y ∨ y + 1 ≤ x
def Adj {a : ℕ} (s : PoleRow a) := 2 ≤ a ∧ s.start 0 = 1 ∧ s.start 1 = 2
def Out (z : Arc) := 1 < z.l ∧ z.r ≤ 4

structure Side (a n : ℕ) where
  pol : PoleRow a
  short : Family n
  loc : ∀ i, i < a → 1 ≤ pol.start i ∧ pol.start i ≤ 3
  chart : ∀ i, i < n → Out (short.tr i)
  reach : ∀ i j, i < a → j < n → MeetsOpposite (pol.start i) (short.tr j)

variable {a b n m : ℕ}

theorem Side.three (s : Side a n) (ha : 3 ≤ a) : Adj s.pol ∧ n = 0 := by
  have h0 := s.loc 0 (by omega)
  have h1 := s.loc 1 (by omega)
  have h2 := s.loc 2 (by omega)
  have h01 := s.pol.sorted 0 1 (by decide) (by omega)
  have h12 := s.pol.sorted 1 2 (by decide) (by omega)
  refine ⟨⟨by omega,by linarith,by linarith⟩,?_⟩
  by_contra! hn
  have u := s.chart 0 (by omega)
  have v := s.reach 2 0 (by omega) (by omega)
  have w := s.reach 0 0 (by omega) (by omega)
  have x := (s.short.tr 0).short
  unfold Out at u
  unfold MeetsOpposite at v w
  grind

theorem Side.two_at (s : Side a n) (ha : 2 ≤ a) {i} (hi : i < n) :
    Adj s.pol ∧ 3 < (s.short.tr i).l ∧ (s.short.tr i).r = 4 := by
  have h0 := s.loc 0 (by omega)
  have h1 := s.loc 1 (by omega)
  have h01 := s.pol.sorted 0 1 (by decide) (by omega)
  have u := s.chart i hi
  have v := s.reach 1 i (by omega) hi
  have w := s.reach 0 i (by omega) hi
  have x := (s.short.tr i).short
  unfold Out at u
  unfold MeetsOpposite at v w
  unfold Adj
  grind

theorem Side.two (s : Side a n) (ha : 2 ≤ a) : n ≤ 1 := by
  by_contra! h
  have ht := (s.two_at ha (i := 0) (by omega)).2
  have hu := (s.two_at ha (i := 1) (by omega)).2
  have hf := s.short.far 0 1 (by omega) (by omega) (by decide)
  have h0 := (s.short.tr 0).ordered
  have h1 := (s.short.tr 1).ordered
  unfold Far at hf
  grind

theorem Side.one (s : Side a n) (ha : 1 ≤ a) : n ≤ 2 := by
  by_contra! hn
  have h := s.loc 0 (by omega)
  have g (i) (hi : i < n) := s.reach 0 i (by omega) hi
  have pair (i j) (hi : i < n) (hj : j < n) (ne : i ≠ j) :
      let x := s.short.tr i
      let y := s.short.tr j
      if s.pol.start 0 ≤ 2 then
        (x.l < 3 ∧ 3 ≤ y.l) ∨ (y.l < 3 ∧ 3 ≤ x.l)
      else (x.r < 2 ∧ 2 ≤ y.r) ∨ (y.r < 2 ∧ 2 ≤ x.r) := by
    have hx := s.chart i hi
    have hy := s.chart j hj
    have hf := s.short.far i j hi hj ne
    have u := (s.short.tr i).ordered
    have v := (s.short.tr j).ordered
    have r := (s.short.tr i).short
    have t := (s.short.tr j).short
    have x := g i hi
    have y := g j hj
    unfold Out at hx hy
    unfold Far at hf
    unfold MeetsOpposite at x y
    dsimp only
    split <;> grind
  have p := pair 0 1 (by omega) (by omega) (by decide)
  have q := pair 0 2 (by omega) (by omega) (by decide)
  have r := pair 1 2 (by omega) (by omega) (by decide)
  split_ifs at p q r <;> grind

theorem Side.sum (s : Side a n) (ha : 1 ≤ a) (h : a ≤ 3) : a+n ≤ 3 := by
  have x := s.one ha
  have y := s.two
  by_cases z : 3 ≤ a
  · have := (s.three z).2
    omega
  omega

theorem Side.full (s : Side a n) (ha : 2 ≤ a) (h : a+n = 3) : Adj s.pol := by
  by_cases ht : 3 ≤ a
  · exact (s.three ht).1
  exact (s.two_at ha (i := 0) (by omega)).1

theorem Side.restricted (s : Side a n) (ha : 1 ≤ a)
    (h : ∀ j, j < n → (s.short.tr j).l = (s.short.tr j).r ∨ 3 ≤ (s.short.tr j).l) :
    n ≤ 1 := by
  by_contra! hn
  have p := s.loc 0 (by omega)
  have g := s.reach 0 0 (by omega) (by omega)
  have k := s.reach 0 1 (by omega) (by omega)
  have i := s.chart 0 (by omega)
  have j := s.chart 1 (by omega)
  have x := h 0 (by omega)
  have y := h 1 (by omega)
  have u := (s.short.tr 0).ordered
  have v := (s.short.tr 1).ordered
  have f := s.short.far 0 1 (by omega) (by omega) (by decide)
  unfold Out at i j
  unfold MeetsOpposite at g k
  unfold Far at f
  grind

structure Chart (F : N → Frame) (a b u d t : ℕ) where
  north : Side a u
  south : Side b d
  extra : PoleRow t
  ev : ℕ → ℝ
  place : ∀ i, i < t → 1 ≤ extra.start i ∧ extra.start i ≤ 3
  gapN : ∀ i j, i < t → j < a → Split (extra.start i) (north.pol.start j)
  gapS : ∀ i j, i < t → j < b → Split (extra.start i) (south.pol.start j)
  gapU : ∀ i j, i < t → j < u → Avoid (extra.start i) (north.short.tr j)
  gapD : ∀ i j, i < t → j < d → Avoid (extra.start i) (south.short.tr j)
  contactU : ∀ i j, i < t → j < u → (north.short.tr j).l = (north.short.tr j).r →
    extra.start i ≤ (north.short.tr j).l → (north.short.tr j).l ≤ extra.start i + 1 →
      ev i = (north.short.tr j).l
  contactD : ∀ i j, i < t → j < d → (south.short.tr j).l = (south.short.tr j).r →
    extra.start i ≤ (south.short.tr j).l → (south.short.tr j).l ≤ extra.start i + 1 →
      ev i = (south.short.tr j).l
  avoid : ∀ i j, i < a → j < d → Avoid (north.pol.start i) (south.short.tr j)
  label : ℕ → N
  inj : ∀ i j, i < 7 → j < 7 → i ≠ j → label i ≠ label j
  dir : ℝ → V
  northV : ∀ i, i < a → ∀ s, s = north.pol.start i ∨ s = north.pol.start i + 1 →
    Vertex (F (label i)) (dir s)
  southV : ∀ i, i < b → ∀ s, s = south.pol.start i ∨ s = south.pol.start i + 1 →
    Vertex (F (label (a+i))) (dir s)
  uV : ∀ j, j < u → (north.short.tr j).l = (north.short.tr j).r →
    Vertex (F (label (a+b+j))) (dir (north.short.tr j).l)
  dV : ∀ j, j < d → (south.short.tr j).l = (south.short.tr j).r →
    Vertex (F (label (a+b+u+j))) (dir (south.short.tr j).l)
  anchor : Vertex (F (label (a+b+u+d))) (dir 4)
  extraV : ∀ i, i < t → Vertex (F (label (a+b+u+d+1+i))) (dir (ev i))

variable {F : N → Frame} {u d t : ℕ}

theorem Chart.both (s : Chart F a b u d t) (ha : a ≤ 3)
    (hn : Adj s.north.pol) (hs : Adj s.south.pol) : HasFour F := by
  obtain ⟨h,p,q⟩ := hn
  obtain ⟨k,r,v⟩ := hs
  have i := s.northV 0 (by omega) 2 (Or.inr (by linarith))
  have j := s.northV 1 (by omega) 2 (Or.inl q.symm)
  have l := s.southV 0 (by omega) 2 (Or.inr (by linarith))
  have m := s.southV 1 (by omega) 2 (Or.inl v.symm)
  exact four_of_points (s.inj _ _ (by omega) (by omega) (by omega))
    (s.inj _ _ (by omega) (by omega) (by omega)) (s.inj _ _ (by omega) (by omega) (by omega))
    (s.inj _ _ (by omega) (by omega) (by omega)) (s.inj _ _ (by omega) (by omega) (by omega))
    (s.inj _ _ (by omega) (by omega) (by omega)) i j l m

end Seven.Crossing
