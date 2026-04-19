import Mathlib
import Mathlib.ModelTheory.Graph
open FirstOrder Language

namespace graph

/-!
# Reproof of instSubsingleton using ext1 (transferred from Mathlib.Probability)

The original proof: ⟨by rintro ⟨⟩ ⟨⟩; rfl⟩
The source technique: ext1 x (set extensionality from probability/measure theory)

Transfer method: reformulate element equality as set equality, apply ext1.
Status: compiles, but artificial — ext1 adds unnecessary complexity.
-/

-- Reproof via set reformulation (Set.univ = {a})
instance instSubsingleton_ext1_v1 : Subsingleton (Language.graph.Relations n) := by
  constructor
  intro a b
  suffices h : (Set.univ : Set (Language.graph.Relations n)) = {a} by
    have hb : b ∈ (Set.univ : Set (Language.graph.Relations n)) := Set.mem_univ b
    rw [h] at hb
    exact Set.mem_singleton_iff.mp hb |>.symm
  -- THE TRANSFERRED TECHNIQUE: set extensionality
  ext1 x
  simp [Set.mem_singleton_iff]
  rcases x with ⟨⟩; rcases a with ⟨⟩; rfl

-- Reproof via singleton injection ({a} = {b})
instance instSubsingleton_ext1_v2 : Subsingleton (Language.graph.Relations n) := by
  constructor
  intro a b
  have h : ({a} : Set (Language.graph.Relations n)) = {b} := by
    -- THE TRANSFERRED TECHNIQUE: set extensionality
    ext1 x
    constructor
    · intro hx; rw [Set.mem_singleton_iff] at hx ⊢
      rcases x with ⟨⟩; rcases b with ⟨⟩; rfl
    · intro hx; rw [Set.mem_singleton_iff] at hx ⊢
      rcases x with ⟨⟩; rcases a with ⟨⟩; rfl
  exact Set.singleton_injective h

end graph
