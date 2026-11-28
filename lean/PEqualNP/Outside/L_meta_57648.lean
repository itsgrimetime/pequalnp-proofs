import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57648 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270650036 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [14, 16]⟩], 17⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
