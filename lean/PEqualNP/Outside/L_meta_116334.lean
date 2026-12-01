import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116334

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.or, [13, 6]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [19, 18]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

theorem witness_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  have all : ∀ k : Fin witness.gates.length,
      (PEqualNP.MetaComplexity.NestedCover.gateAt witness k.val).inputs.all
        (fun i => decide (i < 10 + k.val)) = true := by decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (all ⟨j, hj⟩) i hi)

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17317089 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_116334

theorem PEqualNP.Outside.L_meta_116334 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17317089 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_116334.witness, PEqualNP.Outside.L_meta_116334.witness_gates, PEqualNP.Outside.L_meta_116334.witness_rb, by decide, PEqualNP.Outside.L_meta_116334.witness_represents⟩
