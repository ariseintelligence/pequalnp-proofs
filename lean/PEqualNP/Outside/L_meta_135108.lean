import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_135108 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (13815847094985588880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  let circuit : Circuit := ⟨[
    ⟨.and, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [6]⟩,
    ⟨.or, [1, 8]⟩, ⟨.and, [8, 11]⟩, ⟨.not, [12]⟩,
    ⟨.and, [9, 14]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [10, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩
  refine ⟨circuit, ?_, ?_, ?_⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
