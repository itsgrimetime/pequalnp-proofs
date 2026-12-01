import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116292

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [10, 1]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [9, 12]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [16, 13]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [18, 17]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

theorem witness_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  have all : ∀ k : Fin witness.gates.length,
      (PEqualNP.MetaComplexity.NestedCover.gateAt witness k.val).inputs.all
        (fun i => decide (i < 10 + k.val)) = true := by decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (all ⟨j, hj⟩) i hi)

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17310945 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_116292

theorem PEqualNP.Outside.L_meta_116292 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17310945 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_116292.witness, PEqualNP.Outside.L_meta_116292.witness_gates, PEqualNP.Outside.L_meta_116292.witness_rb, by decide, PEqualNP.Outside.L_meta_116292.witness_represents⟩
