import Seven.Singleton

noncomputable section
open RealInnerProductSpace
namespace Seven

theorem negatives (a : Frame) : ∃ b : Frame, ⇑b = fun i => -a i := by
  apply frame_of
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [inner_neg_left,inner_neg_right,neg_neg,a.inner_eq_ite]

def opp (a : Frame) := Classical.choose (negatives a)

@[simp] theorem opp_apply (a : Frame) (i : I) : opp a i = -a i :=
  congrFun (Classical.choose_spec (negatives a)) i

@[simp] theorem opp_strict (a : Frame) (x : V) : x ∈ Strict (opp a) ↔ -x ∈ Strict a := by
  simp [Strict,inner_neg_left,inner_neg_right]

@[simp] theorem opp_closed (a : Frame) (x : V) : x ∈ Closed (opp a) ↔ -x ∈ Closed a := by
  simp [Closed,inner_neg_left,inner_neg_right]

@[simp] theorem opp_vertex (a : Frame) (x : V) : Vertex (opp a) x ↔ Vertex a (-x) := by
  simp [Vertex,neg_eq_iff_eq_neg]

theorem swapSpecial {a b : Frame} (h : Special a (opp b)) : Special b (opp a) := by
  obtain ⟨x,hx,hy⟩ := h.overlap
  refine ⟨⟨-x,(opp_strict _ _).mp hy,by simpa using hx⟩,?_,?_⟩
  · intro i
    simpa using h.right i
  · intro i
    simpa using h.left i

theorem opp_apart {a b : Frame} (h : Disjoint (Strict a) (Strict b)) :
    Disjoint (Strict (opp a)) (Strict (opp b)) :=
  Set.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp h ((opp_strict _ _).mp hx) ((opp_strict _ _).mp hy)

theorem independent_triples (r : N → N → Prop)
    (sym : ∀ ⦃i j⦄, r i j → r j i) (irr : ∀ i, ¬r i i)
    (uniq : ∀ ⦃i j k⦄, r i j → r i k → j = k) :
    ∃ f g : I ↪ N, ∀ i j, f i ≠ g j ∧ ¬r (f i) (g j) := by
  have pair : ∃ x y : N, x ≠ y ∧ ∀ z, (r x z ∨ r y z) → z = x ∨ z = y := by
    by_cases ht : ∃ i j, r i j
    · obtain ⟨x,y,hxy⟩ := ht
      refine ⟨x,y,fun e => irr y (e ▸ hxy),?_⟩
      rintro z (h|h)
      · exact Or.inr (uniq h hxy)
      · exact Or.inl (uniq h (sym hxy))
    · exact ⟨0,1,by decide,fun z h => (ht (by
        rcases h with t|t
        · exact ⟨0,z,t⟩
        · exact ⟨1,z,t⟩)).elim⟩
  obtain ⟨x,y,xy,hxy⟩ := pair
  obtain ⟨z,hz⟩ : ({x,y}ᶜ : Finset N).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_pair xy]
    decide
  have nz := Finset.mem_compl.mp hz
  have extra : ∃ w, ∀ t, r z t → t = w := by
    by_cases ht : ∃ t, r z t
    · obtain ⟨t,ht⟩ := ht
      exact ⟨t,fun _ h => uniq h ht⟩
    exact ⟨z,fun t h => (ht ⟨t,h⟩).elim⟩
  obtain ⟨w,hw⟩ := extra
  let A : Finset N := insert z {x,y}
  let B : Finset N := (insert w A)ᶜ
  have ha : A.card = 3 := by rw [show A = insert z {x,y} from rfl,
    Finset.card_insert_of_notMem nz, Finset.card_pair xy]
  obtain ⟨f⟩ : Nonempty (I ↪ A) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe,ha]; decide)
  obtain ⟨g⟩ : Nonempty (I ↪ B) := Function.Embedding.nonempty_of_card_le (by
    unfold B
    rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin,Fintype.card_fin]
    have := Finset.card_insert_le w A
    omega)
  refine ⟨f.trans (Function.Embedding.subtype _),g.trans (Function.Embedding.subtype _),?_⟩
  intro i j
  change (f i).val ≠ (g j).val ∧ ¬r (f i).val (g j).val
  have hi := (f i).property
  have hj := (g j).property
  simp only [B,A,Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton] at hi hj
  constructor
  · grind
  intro h
  rcases hi with e|e|e
  · rw [e] at h
    exact hj (Or.inl (hw _ h))
  · rw [e] at h
    exact hj (Or.inr (Or.inr (hxy _ (Or.inl h))))
  · rw [e] at h
    exact hj (Or.inr (Or.inr (hxy _ (Or.inr h))))

structure Grid (r s : I → Frame) : Prop where
  red : ∀ ⦃i j⦄, i ≠ j → Disjoint (Strict (r i)) (Strict (r j))
  blue : ∀ ⦃i j⦄, i ≠ j → Disjoint (Strict (s i)) (Strict (s j))
  meet : ∀ i j, ∃ x, x ≠ 0 ∧ x ∈ Closed (r i) ∧ x ∈ Closed (s j)
  ordinary : ∀ i j, ¬ Special (r i) (s j)
  single : ∀ i j k l x, PointOnly (r i) (s j) x → PointOnly (r k) (s l) x →
    i = k ∨ j = l

def GridObstruction : Prop := ∀ r s, ¬ Grid r s

theorem grid_of_failure {F : N → Frame} (hp : Packing F) (hf : ¬ Incidence F) :
    ∃ r s, Grid r s := by
  let rel := fun i j => Special (F i) (opp (F j))
  have irr (i) : ¬rel i i := by
    intro hs
    obtain ⟨x,hx,hy⟩ := hs.overlap
    have e := (opp_strict _ _).mp hy 0
    rw [inner_neg_right] at e
    linarith [hx 0]
  have uniq : ∀ ⦃i j k⦄, rel i j → rel i k → j = k := by
    intro i j k hij hik
    by_contra hjk
    obtain ⟨p,ha,hb,hc⟩ := special_matching hij hik (opp_apart (hp hjk))
    exact hf ⟨-p,j,k,i,hjk,(opp_vertex _ _).mp hb,(opp_vertex _ _).mp hc,
      by simpa using ha⟩
  obtain ⟨f,g,hfg⟩ := independent_triples rel (fun _ _ h => swapSpecial h) irr uniq
  refine ⟨fun i => F (f i),fun j => opp (F (g j)),fun i j e => hp (f.injective.ne e),
    fun i j e => opp_apart (hp (g.injective.ne e)),?_,fun i j => (hfg i j).2,?_⟩
  · intro i j
    obtain ⟨x,hx,ha,hb⟩ := antipodal (hp (hfg i j).1)
    exact ⟨x,hx,ha,(opp_closed _ _).mpr hb⟩
  · intro i j k l x h h'
    by_contra! hn
    have hac := hp (f.injective.ne hn.1)
    have hbd := opp_apart (hp (g.injective.ne hn.2))
    rcases h.shared h' (.inr hac) (.inr hbd)
      (fun ha hb hc _ => (hf ⟨x,f i,f k,g j,f.injective.ne hn.1,ha,hc,
        (opp_vertex _ _).mp hb⟩).elim) with e|e|e|e
    · rw [e] at hac
      exact Set.disjoint_left.mp hac (centre _) (centre _)
    · rw [e] at hbd
      exact Set.disjoint_left.mp hbd (centre _) (centre _)
    · exact (hfg i l).2 e
    · exact (hfg k j).2 e

theorem incidence_of_grid (noGrid : GridObstruction) : IncidenceLemma := by
  intro F hp
  by_contra hf
  obtain ⟨r,s,g⟩ := grid_of_failure hp hf
  exact noGrid r s g

end Seven
