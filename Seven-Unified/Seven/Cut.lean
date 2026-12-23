import Seven.Corner
noncomputable section
open RealInnerProductSpace
namespace Seven.Trim
variable {a b : Frame}

theorem any_corner (i : I) (h : a i ∈ Strict b) : ∃ w, Slice a b w := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨e,hi,_⟩ := first_two a hj.symm
  obtain ⟨w,s⟩ := corner (show a.reindex e 0 ∈ Strict b by rwa [hi])
  have hc := (permute a e).2.1
  have ht := (permute a e).1
  have swap (x : V) : Site a b w x ↔ Site (a.reindex e) b w x :=
    ⟨fun k => ⟨k.unit,by rw [hc];exact k.left,k.right,k.on⟩,
      fun k => ⟨k.unit,by rw [← hc];exact k.left,k.right,k.on⟩⟩
  obtain ⟨x,hx⟩ := s.meet
  refine ⟨w,s.ne,by rw [← hc]; exact s.left,by rw [← ht];exact s.right,
    ⟨x,(swap x).mpr hx⟩,?_⟩
  intro y hy k
  have z := s.only y ((swap y).mp hy) (fun t g => k t ((swap t).mpr g))
  exact ⟨hy.unit,hy.left,hy.right,fun t g => z.ray t (by rwa [hc])⟩

theorem cut (m : ∃ x, x ≠ 0 ∧ x ∈ Closed a ∧ x ∈ Closed b) (h : ¬ Special a b) :
    ∃ w, Slice a b w := by
  by_cases d : Disjoint (Strict a) (Strict b)
  · exact plain d m
  by_cases ha : ∃ i, a i ∈ Strict b
  · exact ha.elim any_corner
  by_cases hb : ∃ i, b i ∈ Strict a
  · obtain ⟨i,hi⟩ := hb
    obtain ⟨w,hw⟩ := any_corner i hi
    exact ⟨_,hw.symm⟩
  exact (h ⟨Set.not_disjoint_iff.mp d,not_exists.mp ha,not_exists.mp hb⟩).elim

theorem survive (a : Frame) (s : I → Frame) (w : I → V)
    (hd : ∀ ⦃i j⦄, i ≠ j → Disjoint (Strict (s i)) (Strict (s j)))
    (hw : ∀ i, Slice a (s i) (w i)) (j k : I) (jk : j ≠ k) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ∀ i, x * ⟪w i,a j⟫ + y * ⟪w i,a k⟫ ≤ 0 := by
  let f (t : ℝ) := (1-t) • a j + t • a k
  have cf : Continuous f := (continuous_const.sub continuous_id).smul continuous_const
    |>.add (continuous_id.smul continuous_const)
  let D := Set.Ioo (0:ℝ) 1
  let U (i : I) := {t | 0 < ⟪w i,f t⟫}
  have op (i) : IsOpen (U i) := isOpen_lt continuous_const (continuous_const.inner cf)
  have inB (i) (t : ℝ) (ht : t ∈ D) (hu : t ∈ U i) : f t ∈ Strict (s i) := by
    have hx : f t ∈ Closed a := closed_convex a (vertex_closed a j) (vertex_closed a k)
      (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    exact by_contra (fun g => (not_le.mpr hu) ((hw i).left _ hx g))
  by_contra! hh
  have cover (t : ℝ) (ht : t ∈ D) : ∃ i, t ∈ U i := by
    obtain ⟨i,hi⟩ := hh (1-t) t (sub_pos.mpr ht.2) ht.1
    exact ⟨i,by simpa only [U,Set.mem_setOf_eq,f,inner_add_right,real_inner_smul_right] using hi⟩
  have half : (1/2 : ℝ) ∈ D := ⟨by norm_num,by norm_num⟩
  obtain ⟨i,hi⟩ := cover _ half
  let W := ⋃ l : {l // l ≠ i}, U l.val
  have hc : D ⊆ U i ∪ W := by
    intro t ht
    obtain ⟨l,hl⟩ := cover t ht
    by_cases e : l = i
    · exact .inl (e ▸ hl)
    exact .inr (Set.mem_iUnion.mpr ⟨⟨l,e⟩,hl⟩)
  have hall : D ⊆ U i := by
    intro t ht
    by_contra hn
    obtain ⟨u,hu,ha,hb⟩ := isPreconnected_Ioo _ _ (op i)
      (show IsOpen W from isOpen_iUnion fun _ => op _) hc ⟨_,half,hi⟩ ⟨_,ht,(hc ht).resolve_left hn⟩
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hb
    exact Set.disjoint_left.mp (hd l.property) (inB _ _ hu hl) (inB _ _ hu ha)
  have hcl : IsClosed (Closed (s i)) := by
    simp only [Closed,Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_const.inner continuous_id)
  have e : Set.Icc (0:ℝ) 1 ⊆ f ⁻¹' Closed (s i) := by
    rw [← closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact closure_minimal (fun t ht => strict_closed (inB i t ht (hall ht))) (hcl.preimage cf)
  have aj : a j ∈ Closed (s i) := by simpa [f] using (show f 0 ∈ Closed (s i) from e ⟨le_rfl,zero_le_one⟩)
  have ak : a k ∈ Closed (s i) := by simpa [f] using (show f 1 ∈ Closed (s i) from e ⟨zero_le_one,le_rfl⟩)
  have nots {l m : I} (ne : l ≠ m) (g : a m ∈ Closed (s i)) : a l ∉ Strict (s i) := by
    intro hl
    have p := veryAcute hl g (norm_ne_zero_iff.mp (by simp [a.norm_eq_one]))
    rw [a.inner_eq_ite,if_neg ne] at p
    exact lt_irrefl _ p
  change 0 < ⟪w i,f (1/2)⟫ at hi
  simp only [f,inner_add_right,real_inner_smul_right] at hi
  linarith [(hw i).left _ (vertex_closed a j) (nots jk ak),
    (hw i).left _ (vertex_closed a k) (nots jk.symm aj)]

end Seven.Trim
