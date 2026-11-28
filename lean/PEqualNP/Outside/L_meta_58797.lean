import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58797 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279070899 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [14, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [16, 18]⟩], 19⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
