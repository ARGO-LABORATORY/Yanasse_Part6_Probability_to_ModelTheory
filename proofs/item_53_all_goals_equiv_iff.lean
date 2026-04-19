/-
  Yanasse item_53 B_reprove
  Schema 135: all_goals (arity 1)
  Source: Mathlib.Probability/Distributions/Beta.lean — beta_eq_betaIntegralReal
  Target: Mathlib.ModelTheory/DirectLimit.lean — equiv_iff

  Transfer: `all_goals simpa` from source → `all_goals simpa only [map_map'] using h`
  in target. Replaces the original `rw [map_map, map_map] at *; exact h` with a single
  simpa invocation that simultaneously simplifies the goal and the hypothesis.
-/
import Mathlib.ModelTheory.DirectLimit

open FirstOrder Language Structure Set

variable {L : Language} {ι : Type v} [Preorder ι]
variable {G : ι → Type w} [∀ i, L.Structure (G i)]
variable (f : ∀ i j, i ≤ j → G i ↪[L] G j)
variable [IsDirectedOrder ι] [DirectedSystem G fun i j h => f i j h]

/-- Adapted proof of `DirectLimit.equiv_iff` using the transferred `all_goals simpa` schema.

Original proof (Mathlib):
```
  cases x; cases y
  refine ⟨fun xy => ?_, fun xy => ⟨i, hx, hy, xy⟩⟩
  obtain ⟨j, _, _, h⟩ := xy
  obtain ⟨k, ik, jk⟩ := directed_of (· ≤ ·) i j
  have h := congr_arg (f j k jk) h
  apply (f i k ik).injective
  rw [DirectedSystem.map_map, DirectedSystem.map_map] at *
  exact h
```

Adapted proof replaces the final two lines (`rw ... at *; exact h`) with a single
`all_goals simpa only [DirectedSystem.map_map' (f := f)] using h`.

The `simpa` simultaneously:
  1. Simplifies the goal by composing the embedding maps via DirectedSystem.map_map
  2. Simplifies the hypothesis `h` via the same lemma
  3. Closes the goal by matching the simplified hypothesis to the simplified goal
-/
theorem equiv_iff_adapted {x y : Σ i, G i} {i : ι} (hx : x.1 ≤ i) (hy : y.1 ≤ i) :
    (∃ (k : ι) (ik : x.1 ≤ k) (jk : y.1 ≤ k), f x.1 k ik x.2 = f y.1 k jk y.2) ↔
    (f x.1 i hx) x.2 = (f y.1 i hy) y.2 := by
  cases x; cases y
  refine ⟨fun xy => ?_, fun xy => ⟨i, hx, hy, xy⟩⟩
  obtain ⟨j, _, _, h⟩ := xy
  obtain ⟨k, ik, jk⟩ := directed_of (· ≤ ·) i j
  have h := congr_arg (f j k jk) h
  apply (f i k ik).injective
  all_goals simpa only [DirectedSystem.map_map' (f := f)] using h
