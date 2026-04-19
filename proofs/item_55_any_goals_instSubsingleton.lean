/-
  Yanasse item 55 — reproof of instSubsingleton using `any_goals` pattern
  transferred from Mathlib.Probability (schema 320: any_goals, arity 1).

  Source: isGaussian_iff_gaussian_charFun uses `any_goals simpa using hf.eq ..`
  to sweep multiple bilinear form symmetry goals after a complex `refine`.

  Target adaptation: After `refine` and case analysis, `any_goals rfl` closes
  the single remaining reflexivity goal. This is a degenerate application of
  the multi-goal sweep pattern — see reproofs/why.md for full analysis.
-/
import Mathlib.ModelTheory.Graph

open FirstOrder Language

-- Reproof using the any_goals pattern (closest structural analog to source)
instance : Subsingleton (Language.graph.Relations n) := by
  refine ⟨fun a b => ?_⟩
  rcases a with ⟨⟩
  rcases b with ⟨⟩
  any_goals rfl
