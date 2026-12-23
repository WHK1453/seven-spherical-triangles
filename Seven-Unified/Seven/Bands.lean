import Seven.Reach

noncomputable section
open RealInnerProductSpace
namespace Seven
variable {a b : Frame} {p x : V} {v : ℝ → V} {s t : ℝ} {z : Arc}

theorem Pole.miss (h : Pole p v a s) (d : Disjoint (Strict a) (Strict b))
    (f : -p ∉ Closed b) (hl : s < t) (hr : t < s+1) (hx : v t ∈ Closed b) : False := by
  obtain ⟨i,hi,hk⟩ := h.edge t hl hr
  exact f (hi ▸ hk.opposite hx d)

theorem Pole.split (h : Pole p v a s) (k : Pole p v b t) (d : Disjoint (Strict a) (Strict b)) :
    Crossing.Split s t := by
  have hn : -p ∉ Closed b := by
    obtain ⟨i,hi⟩ := k.pole
    intro g
    have z := g i
    rw [← hi,inner_neg_right,real_inner_self_eq_norm_sq,b.norm_eq_one] at z
    norm_num at z
  have e := excluded (by linarith : s ≤ s+1) (by linarith : t ≤ t+1)
    (fun u l r ht hu => h.miss d hn l r (k.mem u ht hu))
  unfold Crossing.Split
  grind

theorem Pole.around (h : Pole p v a 3) (k : Pole p v b t)
    (d : Disjoint (Strict a) (Strict b)) (hi : t < 4) : t ≤ 2 := by
  have e := h.split k d
  unfold Crossing.Split at e
  grind

theorem Short.within (g : Compass p v) (h : Short p v a z) (k : Pole (-p) v b 3)
    (d : Disjoint (Strict a) (Strict b)) (lo : 0 ≤ z.l) (hi : z.l < 4) :
    Uncut.Within z := by
  have e := h.reach g k d lo hi (by norm_num) (by norm_num)
  have hz := z.short
  have ho := z.ordered
  unfold Uncut.Reaches at e
  have l : z.l ≤ 2 := by grind
  have r : 1 ≤ z.r := by grind
  exact ⟨lo,l,r,by linarith⟩

theorem Short.space (g : Compass p v) (h : Short p v a z) (k : Pole p v b s)
    (hd : Disjoint (Strict a) (Strict b)) (hs : 0 ≤ s) (ht : s < 4)
    (hz : Uncut.Within z) : Uncut.Space s z := by
  refine ⟨hs,ht,?_,h.avoid g hd k.mem⟩
  unfold Uncut.Within at hz
  have h1 := z.ordered
  by_contra! hg
  have he := h.outside g hd (by linarith : s-4 ≤ s+1-4)
    (fun t l r => by rw [← g.full t];exact k.mem _ (by linarith) (by linarith))
  grind

theorem Short.clear {y : Arc} (g : Compass p v) (h : Short (-p) v a z) (k : Short p v b y)
    (hd : Disjoint (Strict a) (Strict b)) (hz : z.l < 4) (hy : Uncut.Within y) :
    Uncut.Clear z y := by
  have a1 := h.outside g.neg hd y.ordered (fun _ => k.mem g)
  have a2 := h.leRight g.neg hd y.ordered (fun _ => k.mem g)
    (by unfold Uncut.Within at hy;linarith)
  unfold Uncut.Clear
  grind

end Seven
