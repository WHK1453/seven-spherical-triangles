import Seven.Cross
namespace Seven.Crossing

variable {a b u d t : ℕ} {F : N → Frame}

theorem singleC (s : Chart F a b u d 0) (ha : 2 ≤ a) (hb : 1 ≤ b)
    (ma : a ≤ 3) (mb : b ≤ 3) (tot : a+b+u+d+1 = 7) : HasFour F := by
  have hu := s.north.sum (by omega) ma
  have hd := s.south.sum hb mb
  have hn := s.north.full ha (by omega)
  have hs := s.south.restricted hb (by
    intro j hj
    have p := s.avoid 0 j (by omega) hj
    have q := s.avoid 1 j ha hj
    have g := s.south.chart j hj
    have h := (s.south.short.tr j).ordered
    rw [hn.2.1] at p
    rw [hn.2.2] at q
    unfold Avoid at p q
    unfold Out at g
    grind)
  exact s.both ma hn (s.south.full (by omega) (by omega))

def Fit (p q w : ℝ) := (p = 1 ∧ q = 2 ∧ w = 3) ∨
  (p = 1 ∧ w = 2 ∧ q = 3) ∨ (w = 1 ∧ p = 2 ∧ q = 3)

theorem fit (s : Chart F a b u d t) (ha : 2 ≤ a) (i : ℕ) (hi : i < t) :
    Fit (s.north.pol.start 0) (s.north.pol.start 1) (s.extra.start i) := by
  have p := s.north.loc 0 (by omega)
  have q := s.north.loc 1 ha
  have r := s.north.pol.sorted 0 1 (by decide) ha
  have e := s.place i hi
  have g := s.gapN i 0 hi (by omega)
  have k := s.gapN i 1 hi ha
  unfold Fit
  unfold Split at g k
  grind

theorem Chart.force (s : Chart F a b u d t) (ha : 2 ≤ a) (ht : 1 ≤ t) :
    t = 1 ∧ a = 2 ∧ (∀ j, j < u → (s.north.short.tr j).l = (s.north.short.tr j).r) ∧
      (∀ j, j < d → (s.south.short.tr j).l = (s.south.short.tr j).r) := by
  have h := fit s ha 0 ht
  unfold Fit at h
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h'
    have k := fit s ha 1 (by omega)
    have r := s.extra.sorted 0 1 (by decide) (by omega)
    unfold Fit at k
    grind
  · by_contra! h'
    have k := s.north.loc 2 (by omega)
    have v := s.north.pol.sorted 1 2 (by decide) (by omega)
    have r := s.gapN 0 2 ht (by omega)
    unfold Split at r
    grind
  · intro j hj
    have v := s.north.two_at ha hj
    have g := s.gapU 0 j ht hj
    have w := (s.north.short.tr j).ordered
    unfold Adj at v
    unfold Avoid at g
    grind
  · intro j hj
    have v := s.south.chart j hj
    have g := s.gapD 0 j ht hj
    have p := s.avoid 0 j (by omega) hj
    have q := s.avoid 1 j ha hj
    have w := (s.south.short.tr j).ordered
    unfold Out at v
    unfold Avoid at g p q
    grind

theorem doubleC (s : Chart F a b u d t) (ha : 2 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (le : b ≤ a) (tot : a+b+u+d+1+t = 7) : HasFour F := by
  obtain ⟨et,ea,hu,hd⟩ := s.force ha ht
  have u1 := s.north.two ha
  have d1 := s.south.restricted hb (fun j hj => Or.inl (hd j hj))
  by_cases bb : b = 2
  · have w : s.extra.start 0 = 3 := by
      by_cases h : 0 < u
      · have hn := (s.north.two_at ha h).1
        have f := fit s ha 0 ht
        unfold Adj at hn
        unfold Fit at f
        grind
      have hs := (s.south.two_at (by omega) (i := 0) (by omega)).1
      have p := s.gapS 0 0 ht (by omega)
      have q := s.gapS 0 1 ht (by omega)
      have r := s.place 0 ht
      unfold Adj at hs
      unfold Split at p q
      grind
    have f := fit s ha 0 ht
    have p := s.gapS 0 1 ht (by omega)
    have l := s.south.loc 0 (by omega)
    have r := s.south.loc 1 (by omega)
    have y := s.south.pol.sorted 0 1 (by decide) (by omega)
    unfold Fit at f
    unfold Split at p
    apply s.both (by omega) <;> unfold Adj <;> grind
  have h : 0 < u := by omega
  have k : 0 < d := by omega
  have r := s.north.two_at ha h
  have f := fit s ha 0 ht
  unfold Adj at r
  unfold Fit at f
  have w : s.extra.start 0 = 3 := by grind
  have hL := hu 0 h
  have hR := hd 0 k
  have z : s.ev 0 = 4 := by
    have hw := s.contactU 0 0 ht h hL (by grind) (by grind)
    grind
  have y : (s.south.short.tr 0).l = 4 := by
    have g := s.south.chart 0 k
    have a' := s.south.loc 0 hb
    have b' := s.gapS 0 0 ht hb
    have c' := s.south.reach 0 0 hb k
    unfold Split at b'
    unfold MeetsOpposite at c'
    unfold Out at g
    have hh := s.contactD 0 0 ht k hR (by grind) (by grind)
    grind
  have i := s.uV 0 h hL
  have j := s.dV 0 k hR
  have l := s.extraV 0 ht
  rw [hL,r.2.2] at i
  rw [y] at j
  rw [z] at l
  exact four_of_points (s.inj _ _ (by omega) (by omega) (by omega))
    (s.inj _ _ (by omega) (by omega) (by omega)) (s.inj _ _ (by omega) (by omega) (by omega))
    (s.inj _ _ (by omega) (by omega) (by omega)) (s.inj _ _ (by omega) (by omega) (by omega))
    (s.inj _ _ (by omega) (by omega) (by omega)) i j s.anchor l

end Seven.Crossing
