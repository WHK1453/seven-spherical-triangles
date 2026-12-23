import Seven.Link
noncomputable section
namespace Seven.Parity
abbrev Space := Node → V

theorem vary {U : Set Space} (ho : IsOpen U) {z : Space} (hz : z ∈ U) (i : Node)
    (v : V) : ∃ t : ℝ, 0 < t ∧ Function.update z i (z i + t • v) ∈ U := by
  let f := fun t : ℝ => Function.update z i (z i + t • v)
  have hc : Continuous f := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j
      simp only [f,Function.update_self]
      exact continuous_const.add (continuous_id.smul continuous_const)
    · simp only [f,Function.update_of_ne h]
      exact continuous_const
  have e : f 0 ∈ U := by simpa [f] using hz
  exact (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t)
    ((hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually (ho.eventually_mem e))).exists

theorem linear (x y z v : V) (t : ℝ) :
    det (x+t • v) y z = det x y z + t * det v y z := by
  simp [det]; ring

theorem dense_det (i j k : Node) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Dense {z : Space | det (z i) (z j) (z k) ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨z,hz⟩
  by_contra hn
  have h (a : Space) (ha : a ∈ U) : det (a i) (a j) (a k) = 0 :=
    by_contra fun he => hn ⟨a,ha,he⟩
  have f (x : V) (a : Space) (ha : a ∈ U) : det (a j) (a k) x = 0 := by
    obtain ⟨t,ht,e⟩ := vary ho ha i x
    have g := h _ e
    rw [Function.update_self,Function.update_of_ne ij.symm,Function.update_of_ne ik.symm,
      linear,h a ha,zero_add] at g
    rw [cyc x]
    exact (mul_eq_zero.mp g).resolve_left ht.ne'
  have g (x y : V) (a : Space) (ha : a ∈ U) : det (a k) x y = 0 := by
    obtain ⟨t,ht,e⟩ := vary ho ha j y
    have r := f x _ e
    rw [Function.update_self,Function.update_of_ne jk.symm,linear,f x a ha,zero_add] at r
    rw [cyc y]
    exact (mul_eq_zero.mp r).resolve_left ht.ne'
  have b (x y v : V) : det v x y = 0 := by
    obtain ⟨t,ht,e⟩ := vary ho hz k v
    have r := g x y _ e
    rw [Function.update_self,linear,g x y z hz,zero_add] at r
    exact (mul_eq_zero.mp r).resolve_left ht.ne'
  let e := EuclideanSpace.basisFun I ℝ
  have m := b (e 1) (e 2) (e 0)
  norm_num [det,e,EuclideanSpace.basisFun_apply,PiLp.single_apply,show (1:I) ≠ 2 by decide,show (0:I) ≠ 2 by decide] at m

theorem dense_gp : Dense {z | GP z} := by
  let A := fun i j k : Node => {z : Space | i ≠ j → i ≠ k → j ≠ k → det (z i) (z j) (z k) ≠ 0}
  have d (i j k : Node) : Dense (A i j k) := by
    by_cases a : i = j
    · simp [A,a]
    by_cases b : i = k
    · simp [A,b]
    by_cases c : j = k
    · simp [A,c]
    exact (dense_det i j k a b c).mono (fun _ h _ _ _ => h)
  have op (i j k : Node) : IsOpen (A i j k) := by
    simp only [A,Set.setOf_forall]
    apply isOpen_iInter_of_finite; intro
    apply isOpen_iInter_of_finite; intro
    apply isOpen_iInter_of_finite; intro
    apply isOpen_ne_fun _ continuous_const
    unfold det
    fun_prop
  have hh : {z | GP z} = ⋂ i, ⋂ j, ⋂ k, A i j k := by ext; simp [GP,A]
  rw [hh]
  apply dense_iInter_of_isOpen (fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite (op i j))
  intro i
  exact dense_iInter_of_isOpen (fun j => isOpen_iInter_of_finite (op i j))
    (fun j => dense_iInter_of_isOpen (op i j) (d i j))

end Seven.Parity
