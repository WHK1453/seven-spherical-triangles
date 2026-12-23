import Seven.FinalCases
import Seven.Trace

noncomputable section
open Classical RealInnerProductSpace
namespace Seven

def poles (F : N → Frame) (p : V) : Finset N :=
  Finset.univ.filter (fun i => Vertex (F i) p)

@[simp] theorem mem_poles {F : N → Frame} {p : V} {i : N} :
    i ∈ poles F p ↔ Vertex (F i) p := by simp [poles]

theorem pole_unit {p : V} {b : Frame} (h : Vertex b p) : ‖p‖ = 1 := by
  obtain ⟨i,rfl⟩ := h
  exact b.norm_eq_one i

theorem pole_disjoint (F : N → Frame) (p : V) : Disjoint (poles F p) (poles F (-p)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hh := pole_unit (mem_poles.mp hi)
  obtain ⟨j,hj⟩ := mem_poles.mp hj
  obtain ⟨k,hk⟩ := mem_poles.mp hi
  have h := acute (vertex_closed (F i) k) (vertex_closed (F i) j)
  rw [hj,hk,inner_neg_right,real_inner_self_eq_norm_sq,hh] at h
  norm_num at h

theorem pole_boundary {F : N → Frame} {p : V} (hp : Packing F)
    (hn : 1 ≤ (poles F p).card) (j : N) : p ∉ Strict (F j) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hn
  obtain ⟨k,hk⟩ := mem_poles.mp hi
  intro hx
  by_cases he : j = i
  · subst j
    obtain ⟨l,hl⟩ := exists_ne k
    have h := hx l
    rw [← hk,(F i).inner_eq_ite,if_neg hl] at h
    exact lt_irrefl _ h
  · exact Set.disjoint_left.mp (mixed (hp he)) hx (hk ▸ vertex_closed _ _)

theorem many {F : N → Frame} {p : V} (h : 4 ≤ (poles F p).card) : HasFour F := by
  obtain ⟨f⟩ : Nonempty (Fin 4 ↪ (poles F p)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe,Fintype.card_fin]; exact h)
  exact ⟨p,f.trans (Function.Embedding.subtype _),fun i => mem_poles.mp (f i).property⟩

theorem axis {F : N → Frame} (h : Incidence F) :
    ∃ p : V, ‖p‖ = 1 ∧ 2 ≤ (poles F p).card ∧ 1 ≤ (poles F (-p)).card ∧
      (poles F (-p)).card ≤ (poles F p).card := by
  obtain ⟨p,i,j,k,ne,hi,hj,hk⟩ := h
  have h1 : 2 ≤ (poles F p).card := by
    have hs : ({i,j} : Finset N) ⊆ poles F p := by
      intro l hl
      simp only [Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with rfl|rfl
      · exact mem_poles.mpr hi
      · exact mem_poles.mpr hj
    simpa [ne] using Finset.card_le_card hs
  have h2 : 1 ≤ (poles F (-p)).card := Finset.card_pos.mpr ⟨k,mem_poles.mpr hk⟩
  rcases le_total (poles F (-p)).card (poles F p).card with hl|hl
  · exact ⟨p,pole_unit hi,h1,h2,hl⟩
  · refine ⟨-p,pole_unit hk,h1.trans hl,?_,?_⟩ <;> rw [neg_neg] <;> omega

def nonpolar (F : N → Frame) (p : V) := (poles F p ∪ poles F (-p))ᶜ
def Up (b : Frame) (p : V) :=
  ∃ i j, i ≠ j ∧ 0 < ⟪b i,p⟫ ∧ 0 < ⟪b j,p⟫
def north (F : N → Frame) (p : V) := (nonpolar F p).filter fun i => Up (F i) p
def south (F : N → Frame) (p : V) := (nonpolar F p).filter fun i => Up (F i) (-p)
def crossers (F : N → Frame) (p : V) := nonpolar F p \ (north F p ∪ south F p)

theorem exclusive {b : Frame} {p : V} (h : Up b p) : ¬Up b (-p) := by
  obtain ⟨i,j,ij,hi,hj⟩ := h
  rintro ⟨k,l,kl,hk,hl⟩
  rw [inner_neg_right,neg_pos] at hk hl
  have a : i ≠ k := fun e => hi.not_ge (e.symm ▸ hk.le)
  have c : j ≠ k := fun e => hj.not_ge (e.symm ▸ hk.le)
  have d : i ≠ l := fun e => hi.not_ge (e.symm ▸ hl.le)
  have f : j ≠ l := fun e => hj.not_ge (e.symm ▸ hl.le)
  unfold I at *
  omega

theorem total (F : N → Frame) (p : V) :
    (poles F p).card + (poles F (-p)).card + (north F p).card +
    (south F p).card + (crossers F p).card = 7 := by
  have h1 : Disjoint (north F p) (south F p) := Finset.disjoint_left.mpr
    (fun _ hx hy => exclusive (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  have h2 : north F p ∪ south F p ⊆ nonpolar F p :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h3 := Finset.card_sdiff_add_card_eq_card h2
  rw [Finset.card_union_of_disjoint h1] at h3
  have h4 : (nonpolar F p).card + ((poles F p) ∪ (poles F (-p))).card = 7 := by
    simpa [N, nonpolar] using Finset.card_compl_add_card (poles F p ∪ poles F (-p))
  rw [Finset.card_union_of_disjoint (pole_disjoint F p)] at h4
  unfold crossers
  omega

end Seven
