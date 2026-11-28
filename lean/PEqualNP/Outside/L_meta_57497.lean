import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57497 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375333 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [15]⟩, ⟨.and, [14, 16]⟩], 17⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
