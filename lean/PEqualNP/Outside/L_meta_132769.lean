import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

theorem PEqualNP.Outside.L_meta_132769 :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
        (17339034491040281395 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
      2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C fan evaluates
  let embed : Fin 6 → Fin 8 := fun i => ⟨i.val, by omega⟩
  let D := relabel 6 8 embed C
  have fanD : FanInTwo D := by
    intro g hg
    have inMap : g ∈ C.gates.map (relGate 6 8 embed) := hg
    obtain ⟨original, original_mem, rfl⟩ := List.mem_map.mp inMap
    exact ⟨(fan original original_mem).1, by simpa [relGate] using (fan original original_mem).2⟩
  have nots : PEqualNP.NotBracket.notCount D = PEqualNP.NotBracket.notCount C := by
    simp [D, relabel, PEqualNP.NotBracket.notCount, List.filter_map, Function.comp_def, relGate] <;> congr 1
  have initial (x : Fin 6 → Bool) : Rel 6 8 embed (List.ofFn x) (List.ofFn x ++ [false, true]) := by
    refine ⟨by simp, by simp, ?_⟩
    intro w
    by_cases input : w < 6
    · have bound : w < (List.ofFn x).length := by simpa using input
      simpa [wmap, input, embed] using List.getD_append (List.ofFn x) [false, true] false w bound
    · have shifted : (List.ofFn x ++ [false, true]).length ≤ wmap 6 8 embed w := by
        simp [wmap, input] <;> omega
      have original : (List.ofFn x).length ≤ w := by simpa using Nat.le_of_not_gt input
      rw [List.getD_eq_default _ _ shifted, List.getD_eq_default _ _ original]
  have evalD (x : Fin 6 → Bool) :
      (D.wires (List.ofFn x ++ [false, true])).getD D.output false =
        (17339034491040281395 : Nat).testBit (tableIndex x) := by
    rw [← evaluates x]
    exact (rel_fold 6 8 embed C.gates _ _ (initial x)).2.2 C.output
  let row (mask : Nat) (i : Fin 6) := mask.testBit i.val
  have ab : row 8 ≤ row 24 := by
    change ∀ i : Fin 6, row 8 i ≤ row 24 i
    decide
  have bc : row 24 ≤ row 25 := by
    change ∀ i : Fin 6, row 24 i ≤ row 25 i
    decide
  have cd : row 25 ≤ row 27 := by
    change ∀ i : Fin 6, row 25 i ≤ row 27 i
    decide
  obtain ⟨rank, mono, cap, same⟩ := PEqualNP.MarkedInversionRank.circuit_rank (n := 6) D fanD
  have falls (x y : Fin 6 → Bool) (xy : x ≤ y)
      (hi : (17339034491040281395 : Nat).testBit (tableIndex x) = true)
      (lo : (17339034491040281395 : Nat).testBit (tableIndex y) = false) : rank x < rank y := by
    apply lt_of_le_of_ne (mono xy)
    intro equal
    have value := same x y xy equal D.output ((evalD x).trans hi)
    rw [evalD y, lo] at value
    cases value
  -- Each drop in the output forces a strict increase in inversion rank.
  have first := falls (row 8) (row 24) ab (by decide) (by decide)
  have middle := mono bc
  have last := falls (row 25) (row 27) cd (by decide) (by decide)
  have bound := cap (row 27)
  rw [nots] at bound
  by_contra! small
  have casesCount : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases casesCount with zero | one
  · have bound' : rank (row 27) < 1 := by simpa [zero] using bound
    omega
  · have bound' : rank (row 27) < 2 := by simpa [one] using bound
    omega
