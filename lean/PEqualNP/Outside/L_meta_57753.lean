import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57753

private def circ : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨.or, [0, 1]⟩,
      ⟨.and, [6, 2]⟩,
      ⟨.not, [5]⟩,
      ⟨.and, [5, 3]⟩,
      ⟨.and, [4, 8]⟩,
      ⟨.not, [7]⟩,
      ⟨.or, [10, 6]⟩,
      ⟨.and, [4, 9]⟩,
      ⟨.or, [9, 2]⟩,
      ⟨.or, [14, 12]⟩,
      ⟨.or, [8, 9]⟩,
      ⟨.and, [15, 11]⟩
    ]
    output := 17 }

end PEqualNP.Outside.L_meta_57753

theorem PEqualNP.Outside.L_meta_57753 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (281267899 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57753.circ, ?_, by decide, by decide⟩
  intro g hg
  simp [PEqualNP.Outside.L_meta_57753.circ] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩
