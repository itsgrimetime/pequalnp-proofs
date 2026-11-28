import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59073 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274893756 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [16, 14]⟩, ⟨.or, [12, 19]⟩], 20⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
