module

public import HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import HigherToposTheory.Chapter4.WeakExponentialLimit.InjectiveLimitReflection
-- HTT's functor on components and its map formula are private. The equivalence
-- there also assumes presentability and sets of generating maps. Here only
-- full faithfulness is needed, for an arbitrary simplicial model structure.
import all HigherToposTheory.Chapter4.WeakExponentialLimit.RealizedWeakExponential

/-!
# The bifibrant nerve and localization

For a simplicial model category, the homotopy category of the coherent
nerve of the bifibrant objects maps fully faithfully to the ordinary
localization at weak equivalences. This compares the two notions of
isomorphism used in Higher Algebra, Proposition 2.3.1.9.

First pass from the nerve to components of the mapping spaces. Then
apply the HTT comparison on components, which sends a representative
to the corresponding morphism in the localization.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.WeakExponentialLimit HomotopicalAlgebra
open LeanFormalizations.Quasicategories.SimplicialComponents (ComponentCategory)
open Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.ModelCategory
noncomputable section

variable {C : Type (u + 1)} [Category.{u} C] [ModelCategory C]
  [EnrichedOrdinaryCategory SSet.{u} C]

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private abbrev catC (A : Type (u + 1)) [Category.{u} A] [ModelCategory A]
    [EnrichedOrdinaryCategory SSet.{u} A] := bifibrantSimplicialCategory.{u, u + 1, u, u + 1} A

local notation "B" => catC C
local notation "N" => simplicialNerveFunctor.obj (B)
local notation "Q" => MorphismProperty.Q (weakEquivalences C)

private def nerveToComponents :
    (N).HomotopyCategory ⥤ ComponentCategory.{u + 1} (B) :=
  nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u + 1} (B))

private theorem nerveToComponents_obj (x : (N) _⦋0⦌) :
    nerveToComponents.obj (HomotopyCategory.mk x) =
      LeanFormalizations.Quasicategories.SimplicialComponents.of (coherentNerveVertexEquiv (B) x) := by
  rw [coherentNerveVertexEquiv_eval]
  rfl

private instance : (nerveToComponents (C := C)).IsEquivalence :=
  inferInstanceAs (nerveHomotopyCategoryToComponents
    (ForgetEnrichment SSet.{u + 1} (B))).IsEquivalence

/-- HTT's comparison uses lift parameter zero. Repackage the objects
without changing the mapping spaces. -/
private def shrink :
    ComponentCategory.{u + 1} (B) ⥤
      ComponentCategory.{u + 1} (bifibrantSimplicialCategory.{u, u + 1, u, 0} C) where
  obj X := ULift.up X.down
  map f := f

private instance : (shrink (C := C)).Full where
  map_surjective f := ⟨f, rfl⟩

private instance : (shrink (C := C)).Faithful where
  map_injective h := h

private def tensors (hC : IsSimplicialModelCategory.{u} C) :
    EnrichedModelTensors SSet.{u} C :=
  (Classical.choose hC).enrichedModelTensors (Classical.choose_spec hC)

private theorem component_faithful (T : EnrichedModelTensors SSet.{u} C) :
    (bifibrantComponentsToLocalization T).Faithful where
  map_injective {X Y} {f g} he := by
    obtain ⟨a, ha⟩ := components_map_surjective (M := C) (X := X.down) (Y := Y.down) f
    obtain ⟨b, hb⟩ := components_map_surjective (M := C) (X := X.down) (Y := Y.down) g
    rw [← ha, ← hb] at he
    have hab := (bifibrantComponentsToLocalization_map T a).symm.trans
      (he.trans (bifibrantComponentsToLocalization_map T b))
    exact ha.symm.trans ((toBifibrantComponents_map_eq C T a b hab).trans hb)

private theorem component_full (T : EnrichedModelTensors SSet.{u} C) :
    (bifibrantComponentsToLocalization T).Full where
  map_surjective {X Y} f := by
    let : IsCofibrant X.down.obj := X.down.property.1
    let : IsFibrant Y.down.obj := Y.down.property.2
    obtain ⟨a, ha⟩ := map_surjective_of_isLocalization (Q) X.down.obj Y.down.obj f
    refine ⟨(toBifibrantComponents.{u, u + 1, u, 0} C).map
      (ObjectProperty.homMk (X := X.down) (Y := Y.down) a), ?_⟩
    exact (bifibrantComponentsToLocalization_map T _).trans ha

/-- The comparison from the homotopy category of the bifibrant nerve
to the localization of the model category at weak equivalences. -/
public def bifibrantNerveToLocalization (hC : IsSimplicialModelCategory.{u} C) :
    (simplicialNerveFunctor.obj
      (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} C)).HomotopyCategory ⥤
        (weakEquivalences C).Localization :=
  nerveToComponents ⋙ shrink ⋙ bifibrantComponentsToLocalization (tensors hC)

public instance bifibrantNerveToLocalization_faithful (hC : IsSimplicialModelCategory.{u} C) :
    (bifibrantNerveToLocalization hC).Faithful := by
  let := component_faithful (tensors hC)
  unfold bifibrantNerveToLocalization
  infer_instance

public instance bifibrantNerveToLocalization_full (hC : IsSimplicialModelCategory.{u} C) :
    (bifibrantNerveToLocalization hC).Full := by
  let := component_full (tensors hC)
  unfold bifibrantNerveToLocalization
  infer_instance

/-- Morphisms between bifibrant objects in the localization are exactly the
classes of morphisms in the coherent nerve. -/
public def bifibrantNerveToLocalizationFullyFaithful (hC : IsSimplicialModelCategory.{u} C) :
    (bifibrantNerveToLocalization hC).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful _

/-- A vertex maps to the image of its underlying object in the localization. -/
public theorem bifibrantNerveToLocalization_obj (hC : IsSimplicialModelCategory.{u} C)
    (x : (simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} C)) _⦋0⦌) :
    (bifibrantNerveToLocalization hC).obj (HomotopyCategory.mk x) =
      (weakEquivalences C).Q.obj ((coherentNerveVertexEquiv _ x).down.obj) := by
  unfold bifibrantNerveToLocalization
  rw [Functor.comp_obj, nerveToComponents_obj]
  rfl

end
end HigherAlgebra.ModelCategory
