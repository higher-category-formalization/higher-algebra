module

public import HASpec.Ch02.S02.S05.I003
import HigherAlgebra.Operad.Bifunctor

public section

open CategoryTheory HigherAlgebra.Operad

universe u

namespace HABook

/-- Higher Algebra, Definition 2.2.5.3. Bifunctors of ∞-operads form a full ∞-subcategory of
maps over `N(Fin∗)`, and precomposition with a bifunctor determines a unique comparison from
algebras to bifunctors. -/
theorem operadBifunctorsAndTensorProduct : HASpec.operadBifunctorsAndTensorProduct.{u} := by
  intro F _ _ smash P Q R _ _ _ p q r _ _ _
  refine ⟨quasicategory_bifunctorSubcomplex smash p q r, fun f hf ↦ ?_⟩
  refine ⟨fun X _ s _ ↦ ⟨quasicategory_algebraSubcomplex r s,
    quasicategory_bifunctorSubcomplex smash p q s, ?_⟩, ?_⟩
  · obtain ⟨θ, hθ, huniq⟩ := IsOperadBifunctor.existsUnique_precomp s hf
    exact ⟨θ, hθ.trans (Category.assoc _ _ _),
      fun θ' hθ' ↦ huniq θ' (hθ'.trans (Category.assoc _ _ _).symm)⟩
  · refine ⟨fun h X _ s hs θ hθ ↦ ?_, fun h X _ s hs ↦ ?_⟩
    · exact (IsOperadBifunctor.exhibitsOperadTensorProduct_iff hf).1
        (fun Y _ t ht ↦ let ⟨θ₀, hθ₀, heq⟩ := h Y t ht
          ⟨θ₀, hθ₀.trans (Category.assoc _ _ _).symm, heq⟩)
        X s hs θ (hθ.trans (Category.assoc _ _ _).symm)
    · obtain ⟨θ, hθ, heq⟩ := (IsOperadBifunctor.exhibitsOperadTensorProduct_iff hf).2
        (fun Y _ t ht θ' hθ' ↦ h Y t ht θ' (hθ'.trans (Category.assoc _ _ _))) X s hs
      exact ⟨θ, hθ.trans (Category.assoc _ _ _), heq⟩

end HABook
