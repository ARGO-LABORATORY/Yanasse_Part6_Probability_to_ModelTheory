/-
  Yanasse item 59 — B_reprove attempt
  Schema 413: push (arity 3)
  Source: Mathlib.Probability (push Not at h / push _ ∈ _)
  Target: Mathlib.ModelTheory.DirectLimit.equiv_lift

  Result: CLOSED — the proof compiles.
  Uses `push Not at h` (the transferred schema) to transform the negated
  surjectivity hypothesis from ¬∃ a, F a = x into ∀ a, F a ≠ x.
  Then exhibits the same witness as the original proof to derive contradiction.

  Assessment: the push Not step does real logical work (distributing negation
  through an existential), but the resulting proof is strictly longer than the
  original direct `use` approach. This is not a technique discovery — it's an
  artificial detour that adds by_contra/push_neg/contradiction steps where a
  direct witness suffices.
-/
import Mathlib.ModelTheory.DirectLimit

universe v w w' u₁

namespace FirstOrder.Language.DirectLimit

open FirstOrder Language

variable {L : Language} {ι : Type v} [Preorder ι]
variable {G : ι → Type w} [∀ i, L.Structure (G i)]
variable (f : ∀ i j, i ≤ j → G i ↪[L] G j)
variable [IsDirectedOrder ι] [DirectedSystem G fun i j h => f i j h]
variable [Nonempty ι]
variable (G' : ι → Type w') [∀ i, L.Structure (G' i)]
variable (f' : ∀ i j, i ≤ j → G' i ↪[L] G' j)
variable (g : ∀ i, G i ≃[L] G' i)
variable [DirectedSystem G' fun i j h => f' i j h]

/-- Re-prove equiv_lift using `push Not` in the surjectivity subgoal.
    Source tactic from Mathlib.Probability: `push Not at h_exists` pushes negation
    through existential quantifiers after `by_cases`. Here we apply the same pattern
    to restructure the negated surjectivity hypothesis. -/
noncomputable def equiv_lift_via_push_neg
    (H_commuting : ∀ i j hij x, g j (f i j hij x) = f' i j hij (g i x)) :
    Language.DirectLimit G f ≃[L] Language.DirectLimit G' f' := by
  let U i : G i ↪[L] Language.DirectLimit G' f' := (of L _ G' f' i).comp (g i).toEmbedding
  let F : Language.DirectLimit G f ↪[L] Language.DirectLimit G' f' := lift L _ G f U <| by
    intro _ _ _ _
    simp only [U, Embedding.comp_apply, Equiv.coe_toEmbedding, H_commuting, of_f]
  have surj_f : Function.Surjective F := by
    intro x
    -- by_contra + push Not: the transferred schema pattern
    by_contra h
    push Not at h
    -- h : ∀ (a : DirectLimit G f), F a ≠ x
    rcases x with ⟨i, pre_x⟩
    have key : F (of L _ G f i ((g i).symm pre_x)) =
        of L _ G' f' i pre_x := by
      change (lift L _ G f U _) (of L _ G f i ((g i).symm pre_x)) = _
      rw [lift_of]
      simp only [U, Embedding.comp_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
    have of_eq : (of L _ G' f' i) pre_x = Quot.mk _ ⟨i, pre_x⟩ := rfl
    rw [of_eq] at key
    exact h _ key
  exact ⟨Equiv.ofBijective F ⟨F.injective, surj_f⟩, F.map_fun', F.map_rel'⟩

end FirstOrder.Language.DirectLimit
