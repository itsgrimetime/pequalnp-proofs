import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57707 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274861886 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [16, 13]⟩], 17⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
