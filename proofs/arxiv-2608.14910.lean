import OMAStatements.S_arxiv_2608_14910
import Mathlib

open OMA.S_arxiv_2608_14910

namespace OMA.P_arxiv_2608_14910

lemma mem_ctrim1 (la : YoungDiagram) (c : ℕ × ℕ) :
    c ∈ ctrim1 la ↔ c ∈ la ∧ (c.1 + 1, c.2) ∈ la := by
  rw [← YoungDiagram.mem_cells, ← YoungDiagram.mem_cells, ← YoungDiagram.mem_cells]
  simp [ctrim1]

lemma mem_rtrim1 (mu : YoungDiagram) (c : ℕ × ℕ) :
    c ∈ rtrim1 mu ↔ c ∈ mu ∧ (c.1, c.2 + 1) ∈ mu := by
  rw [← YoungDiagram.mem_cells, ← YoungDiagram.mem_cells, ← YoungDiagram.mem_cells]
  simp [rtrim1]

end OMA.P_arxiv_2608_14910

open OMA.P_arxiv_2608_14910

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_14910.main := by
  intro la mu hle
  set N := nuMinus la mu with hN
  set Pp := nuPlus la mu with hPp
  have corner : ∀ b ∈ Pp.cells \ N.cells,
      (b.1 + 1, b.2) ∉ Pp ∧ (b.1, b.2 + 1) ∉ Pp := by
    intro b hb
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, hN, hPp, nuMinus,
      nuPlus, YoungDiagram.mem_sup, YoungDiagram.mem_inf, mem_ctrim1, mem_rtrim1] at hb
    rw [hPp, nuPlus, YoungDiagram.mem_inf, YoungDiagram.mem_inf]
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    push Not at h3
    exact ⟨fun h => h3.1 h1 h.1, fun h => h3.2 h2 h.2⟩
  have key : ∀ S ⊆ Pp.cells \ N.cells, IsLowerSet ((N.cells ∪ S : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro S hS a b hba ha
    rw [Finset.mem_coe, Finset.mem_union] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (N.isLowerSet hba ha)
    · have haP : a ∈ Pp.cells := (Finset.mem_sdiff.mp (hS ha)).1
      by_cases hab : b = a
      · exact Or.inr (hab ▸ ha)
      · left
        by_contra hbN
        have hbP : b ∈ Pp.cells := Pp.isLowerSet hba haP
        obtain ⟨c1, c2⟩ := corner b (Finset.mem_sdiff.mpr ⟨hbP, hbN⟩)
        have h1 := hba.1
        have h2 := hba.2
        have hlt : b.1 < a.1 ∨ b.2 < a.2 := by
          by_contra hc
          push Not at hc
          exact hab (Prod.ext (le_antisymm h1 hc.1) (le_antisymm h2 hc.2))
        rcases hlt with hlt | hlt
        · apply c1
          rw [← YoungDiagram.mem_cells]
          exact Pp.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, h2⟩) haP
        · apply c2
          rw [← YoungDiagram.mem_cells]
          exact Pp.isLowerSet (Prod.mk_le_mk.mpr ⟨h1, by omega⟩) haP
  refine ⟨corner, ⟨{
    toFun := fun ν => ⟨ν.1.cells \ N.cells,
      Finset.sdiff_subset_sdiff (YoungDiagram.cells_subset_iff.mpr ν.2.2) subset_rfl⟩
    invFun := fun S => ⟨⟨N.cells ∪ S.1, key S.1 S.2⟩,
      YoungDiagram.cells_subset_iff.mp Finset.subset_union_left,
      YoungDiagram.cells_subset_iff.mp (Finset.union_subset
        (YoungDiagram.cells_subset_iff.mpr hle) (S.2.trans Finset.sdiff_subset))⟩
    left_inv := ?_
    right_inv := ?_
    map_rel_iff' := ?_ }⟩⟩
  · intro ν
    apply Subtype.ext
    apply YoungDiagram.ext
    exact Finset.union_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr ν.2.1)
  · intro S
    apply Subtype.ext
    apply Finset.union_sdiff_cancel_left
    rw [Finset.disjoint_left]
    intro x hx hxS
    exact (Finset.mem_sdiff.mp (S.2 hxS)).2 hx
  · intro a b
    simp only [Equiv.coe_fn_mk, Subtype.mk_le_mk]
    constructor
    · intro h
      show a.1 ≤ b.1
      rw [← YoungDiagram.cells_subset_iff]
      intro x hx
      by_cases hxN : x ∈ N.cells
      · exact YoungDiagram.cells_subset_iff.mpr b.2.1 hxN
      · exact (Finset.mem_sdiff.mp (h (Finset.mem_sdiff.mpr ⟨hx, hxN⟩))).1
    · intro h
      exact Finset.sdiff_subset_sdiff (YoungDiagram.cells_subset_iff.mpr h) subset_rfl
