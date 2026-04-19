import Mathlib
import LeanProject.Extract
open FirstOrder Language

universe v w w'

/-- Alternative proof of equiv_lift using by_cases (transferred from Mathlib.Probability).
    The source pattern case-splits on IsSFiniteKernel κ to handle the degenerate case
    where compProd is zero. Here we case-split on Function.Surjective F, the structural
    condition needed to promote an embedding to an equivalence. -/
noncomputable def equiv_lift_bycases
    {L : Language} {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type w} [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j)
    [DirectedSystem G fun i j h => f i j h]
    {G' : ι → Type w'} [∀ i, L.Structure (G' i)]
    (f' : ∀ i j, i ≤ j → G' i ↪[L] G' j)
    (g : ∀ i, G i ≃[L] G' i)
    [DirectedSystem G' fun i j h => f' i j h]
    (H_commuting : ∀ i j hij x, g j (f i j hij x) = f' i j hij (g i x)) :
    Language.DirectLimit G f ≃[L] Language.DirectLimit G' f' := by
  let U i : G i ↪[L] Language.DirectLimit G' f' :=
    (Language.DirectLimit.of L _ G' f' i).comp (g i).toEmbedding
  let F : Language.DirectLimit G f ↪[L] Language.DirectLimit G' f' :=
    Language.DirectLimit.lift L _ G f U <| by
      intro _ _ _ _
      simp only [U, Embedding.comp_apply, Language.Equiv.coe_toEmbedding,
        H_commuting, Language.DirectLimit.of_f]
  -- TRANSFERRED by_cases PATTERN:
  -- Source (Probability): by_cases hκ : IsSFiniteKernel κ
  --   pos → unfold compProd, use algebraic properties
  --   neg → operation degenerates, simp closes trivially
  -- Adaptation (ModelTheory): by_cases hsurj : Function.Surjective F
  --   pos → construct equiv from bijection
  --   neg → derive contradiction (surjectivity follows from g_i being equivalences)
  by_cases hsurj : Function.Surjective F
  · exact ⟨Equiv.ofBijective F ⟨F.injective, hsurj⟩, F.map_fun', F.map_rel'⟩
  · exfalso
    apply hsurj
    intro x
    rcases x with ⟨i, pre_x⟩
    use Language.DirectLimit.of L _ G f i ((g i).symm pre_x)
    simp only [F, U, Language.DirectLimit.lift_of, Embedding.comp_apply,
      Language.Equiv.coe_toEmbedding, Language.Equiv.apply_symm_apply]
    rfl
