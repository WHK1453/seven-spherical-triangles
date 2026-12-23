import Seven.Arcs

namespace Seven
namespace Uncut
def Within (a : Arc) := 0 ≤ a.l ∧ a.l ≤ 2 ∧ 1 ≤ a.r ∧ a.r ≤ 3

noncomputable def Box (a : Arc) : I := if a.l < 1 then 0 else if a.r ≤ 2 then 1 else 2

theorem box_diff {a b : Arc} (ha : Within a) (hb : Within b) (hf : Far a b) :
    Box a ≠ Box b := by
  have h := a.short
  have k := b.short
  unfold Within at ha hb
  unfold Far at hf
  unfold Box
  split_ifs <;> grind

structure EndPair (x y : Arc) : Prop where
  hx : Within x
  hy : Within y
  xl : x.l < 1
  yr : 2 < y.r
  wide : 2 + x.l < y.r

theorem wide_pair {x y z : Arc} (hx : Within x) (hy : Within y) (hz : Within z)
    (h0 : Box x = 0) (h1 : Box y = 1) (h2 : Box z = 2)
    (hxy : Far x y) (hyz : Far y z) : EndPair x z := by
  have u := x.short
  have v := y.short
  have w := z.short
  have e := y.ordered
  refine ⟨hx,hz,?_,?_,?_⟩
  all_goals
    unfold Within at hx hy hz
    unfold Far at hxy hyz
    unfold Box at h0 h1 h2
    grind

structure Base (a n : ℕ) where
  family : Family n
  fit : ∀ i, i < n → Within (family.tr i)
  more : PoleRow (a-1)
  loc : ∀ i, i < a-1 → 0 ≤ more.start i ∧ more.start i ≤ 2
  opp : ∀ i j, i < a-1 → j < n → MeetsOpposite (more.start i) (family.tr j)

variable {a n : ℕ}
theorem Base.cap (s : Base a n) : n ≤ 3 := by
  let g := fun i : Fin n => Box (s.family.tr i)
  have hi : Function.Injective g := by
    intro i j hh
    by_contra h
    exact box_diff (s.fit i i.isLt) (s.fit j j.isLt)
      (s.family.far i j i.isLt j.isLt (by exact fun e => h (Fin.ext e))) hh
  simpa [I] using Fintype.card_le_of_injective g hi

theorem Base.extremes (s : Base a 3) :
    ∃ i k, i < 3 ∧ k < 3 ∧ EndPair (s.family.tr i) (s.family.tr k) := by
  let g := fun i : I => Box (s.family.tr i)
  have hi : Function.Injective g := by
    intro i j hh
    by_contra h
    exact box_diff (s.fit i i.isLt) (s.fit j j.isLt)
      (s.family.far i j i.isLt j.isLt (by exact fun e => h (Fin.ext e))) hh
  have hsur := Finite.surjective_of_injective hi
  obtain ⟨i,hi⟩ := hsur 0
  obtain ⟨j,hj⟩ := hsur 1
  obtain ⟨k,hk⟩ := hsur 2
  have ij : i.val ≠ j.val := by
    intro h
    rw [Fin.ext h,hj] at hi
    contradiction
  have jk : j.val ≠ k.val := by
    intro h
    rw [Fin.ext h,hk] at hj
    contradiction
  exact ⟨i,k,i.isLt,k.isLt,wide_pair (s.fit _ i.isLt) (s.fit _ j.isLt) (s.fit _ k.isLt)
    hi hj hk (s.family.far i j i.isLt j.isLt ij) (s.family.far j k j.isLt k.isLt jk)⟩

theorem Base.two (s : Base a n) (ha : 2 ≤ a) : n ≤ 1 := by
  by_contra! hn
  have h := s.loc 0 (by omega)
  have x := s.fit 0 (by omega)
  have y := s.fit 1 (by omega)
  have z := s.family.far 0 1 (by omega) (by omega) (by decide)
  have p := s.opp 0 0 (by omega) (by omega)
  have q := s.opp 0 1 (by omega) (by omega)
  have u := (s.family.tr 0).short
  have v := (s.family.tr 1).short
  have m := (s.family.tr 0).ordered
  have k := (s.family.tr 1).ordered
  unfold Within at x y
  unfold MeetsOpposite at p q
  unfold Far at z
  grind

theorem Base.three (s : Base a n) (ha : 3 ≤ a) : n = 0 := by
  by_contra! hn
  have h := s.loc 0 (by omega)
  have i := s.loc 1 (by omega)
  have x := s.fit 0 (by omega)
  have p := s.opp 0 0 (by omega) (by omega)
  have q := s.opp 1 0 (by omega) (by omega)
  have y := s.more.sorted 0 1 (by decide) (by omega)
  have u := (s.family.tr 0).short
  unfold Within at x
  unfold MeetsOpposite at p q
  grind

def Space (s : ℝ) (x : Arc) :=
  0 ≤ s ∧ s < 4 ∧ s+1 ≤ x.l+4 ∧ Avoid s x

theorem fixed {x y : Arc} {s t : ℝ} (h : EndPair x y)
    (hs : Space s x ∧ Space s y) (ht : Space t x ∧ Space t y) (hst : s+1 ≤ t) :
    s = 1 ∧ x.r = 1 ∧ y.l = 2 ∧ y.r ≤ t ∧ t ≤ 3+x.l := by
  obtain ⟨a,b,c,d,e⟩ := h
  unfold Within at a b
  unfold Space Avoid at hs ht
  grind

def Clear (z x : Arc) := z.l = z.r ∨
  ((z.r ≤ x.l ∨ x.r ≤ z.l) ∧ z.r ≤ 4+x.l)

def Reaches (s : ℝ) (a : Arc) := (a.l ≤ s-1 ∧ s-2 ≤ a.r) ∨ (s+2 ≤ a.r ∧ a.l ≤ s+3)

theorem no_extra {x y z : Arc} {s t : ℝ} (h : EndPair x y)
    (hs : Space s x ∧ Space s y) (ht : Space t x ∧ Space t y) (hst : s+1 ≤ t)
    (hz : 0 ≤ z.l ∧ z.l < 4) (p : Reaches s z) (q : Reaches t z)
    (hx : Clear z x) (hy : Clear z y) : False := by
  obtain ⟨u,v,w,f,g⟩ := fixed h hs ht hst
  obtain ⟨a,b,c,d,e⟩ := h
  unfold Within at a b
  have i := z.short
  have j := z.ordered
  unfold Clear at hx hy
  unfold Reaches at p q
  grind

structure Chart (a b u d : ℕ) where
  north : Base a u
  south : Base b d
  np : PoleRow a
  upper : ℕ → Arc
  position : ∀ i j, i < a → j < d → Space (np.start i) (south.family.tr j)
  bounds : ∀ i, i < u → 0 ≤ (upper i).l ∧ (upper i).l < 4
  clear : ∀ i j, i < u → j < d → Clear (upper i) (south.family.tr j)
  opposed : ∀ i j, i < a → j < u → Reaches (np.start i) (upper j)

theorem no_uncut {a b u d : ℕ} (s : Chart a b u d) (t : a+b+u+d = 7)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (ma : a ≤ 3) (mb : b ≤ 3) : False := by
  have hu := s.north.two ha
  have h3 := s.north.three
  have hd := s.south.cap
  have h2 := s.south.two
  have h4 := s.south.three
  have he : d = 3 := by omega
  subst d
  obtain ⟨i,k,hi,hk,hik⟩ := s.south.extremes
  have ok (l) (hl : l < a) :=
    And.intro (s.position l i hl hi) (s.position l k hl hk)
  have h0 := ok 0 (by omega)
  have h1 := ok 1 (by omega)
  have h01 := s.np.sorted 0 1 (by decide) (by omega)
  have ha2 : a = 2 := by
    by_contra hn
    have e1 := (fixed hik h0 h1 h01).1
    have e2 := (fixed hik h1 (ok 2 (by omega))
      (s.np.sorted 1 2 (by decide) (by omega))).1
    linarith
  have hpos : 0 < u := by omega
  exact no_extra hik h0 h1 h01 (s.bounds 0 hpos)
    (s.opposed 0 0 (by omega) hpos) (s.opposed 1 0 (by omega) hpos)
    (s.clear 0 i hpos hi) (s.clear 0 k hpos hk)

end Uncut
end Seven
