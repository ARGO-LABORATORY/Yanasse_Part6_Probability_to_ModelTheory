# Yanasse Part 6: Probability Theory &rarr; Model Theory

New Lean 4 proofs in first-order model theory, discovered by transferring tactic invocation patterns from Probability Theory via GPU-accelerated relational analogy matching.

> **Method.** GPU-accelerated NP-hard relational analogy (Deep Vision, running on a MacBook Air via Apple MPS) identifies structurally similar proof states across 217,133 Mathlib-extracted entries; an AI reasoning agent semantically adapts the source tactic pattern to the target theorem. The matching engine is entirely domain-independent.

## Repository contents

| File | Description |
|------|-------------|
| `yanasse_part6.tex` | Paper (LaTeX source) |
| `yanasse_part6.pdf` | Compiled paper |
| `proofs/item_52_ext1_instSubsingleton.lean` | New proof: `ext1` schema &rarr; set-reformulation detour on graph-language relation uniqueness (artificial) |
| `proofs/item_53_all_goals_equiv_iff.lean` | New proof: `all_goals simpa only [map_map']` &rarr; proof compression on directed-colimit equivalence (genuine --- strongest in pair) |
| `proofs/item_55_any_goals_instSubsingleton.lean` | New proof: `any_goals rfl` schema &rarr; single-goal reflexivity on graph-language relations (degenerate) |
| `proofs/item_57_by_cases_equiv_lift.lean` | New proof: `by_cases` schema &rarr; surjectivity case-split on direct-limit isomorphism (structural) |
| `proofs/item_59_push_neg_equiv_lift.lean` | New proof: `push Not` schema &rarr; negation distribution in surjectivity proof of direct-limit isomorphism (structural) |

## Results

5 new Lean-verified proofs from 5 successful schema transfers out of 10 attempts (50% schema success rate --- highest in the series). Zero `sorry` declarations. The proofs target 3 distinct theorems in Model Theory:

- **`equiv_iff`** (ModelTheory.DirectLimit): elements in a directed colimit are equivalent iff their images agree at a common index.
- **`equiv_lift`** (ModelTheory.DirectLimit): pointwise equivalences of directed systems lift to direct-limit isomorphisms.
- **`instSubsingleton`** (ModelTheory.Graph): the graph language has at most one relation symbol per arity.

| Item | Source schema | Target theorem | Adaptation |
|------|--------------|----------------|------------|
| 52 | `ext1 x` | `instSubsingleton` | Set-reformulation detour using `ext1` on `Set.univ = {a}`; artificial --- original 1-line proof is strictly better |
| 53 | `all_goals simpa` | `equiv_iff` | `all_goals simpa only [DirectedSystem.map_map' (f := f)] using h` --- collapses 2-line `rw...at *; exact h` into atomic simplify-and-close; **strongest transfer in pair** |
| 55 | `any_goals simpa using hf.eq` | `instSubsingleton` | `any_goals rfl` after constructor case analysis; degenerate --- single goal, combinator is identity |
| 57 | `by_cases hk : IsSFiniteKernel k` | `equiv_lift` | `by_cases hsurj : Function.Surjective F` --- surjectivity case-split promoting embedding to equivalence; structural |
| 59 | `push Not at h_exists` | `equiv_lift` | `by_contra h; push Not at h` --- distributes negation through existential in surjectivity subgoal; structural |

## Key finding: degenerate-attractor phenomenon

6 of 10 schemas were matched by the QAP to the same tiny theorem (`instSubsingleton`, 3 entities in `Graph.lean`), where any tactic can be made to compile trivially. The 4 schemas that escaped this attractor &mdash; matched to `equiv_iff` and `equiv_lift` in `DirectLimit.lean` (43-53 entities) &mdash; produced the pair's genuine transfers. This motivates a minimum-entity-count filter for future QAP target selection.

## Cumulative series results (Parts 1-6)

| Pair | Successes / Attempts | Rate |
|------|---------------------|------|
| Prob &rarr; RepresentationTheory (Part 1) | 4/10 | 40% |
| Prob &rarr; SetTheory (Part 2) | 4/10 | 40% |
| Prob &rarr; Condensed (Part 3) | 2/10 | 20% |
| Prob &rarr; FieldTheory (Part 4) | 4/10 | 40% |
| Prob &rarr; Dynamics (Part 5) | 4/10 | 40% |
| Prob &rarr; ModelTheory (Part 6) | 5/10 | 50% |
| **Total** | **23/60** | **38%** |

25 Lean-verified new proofs across 11 distinct theorems in 6 areas of mathematics.

## Citation

```
Linhares, A. "Yanasse: Finding New Proofs from Deep Vision's Analogies --- Part 6:
Probability Theory → Model Theory," Argolab.org Report for Dissemination, 2026.
```

## License

MIT
