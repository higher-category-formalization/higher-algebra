module

public import HigherAlgebra.Module.ModuleSections
public import HigherToposTheory.Chapter2.InitialSectionEvaluation
import HigherAlgebra.Fibrations.SectionEvaluation
import HigherAlgebra.Quasicategory.EdgeEndpoints
import HigherAlgebra.Quasicategory.TransportNaturality

/-!
# The values of a module on the left module operad

Modules over a fixed algebra are sections of the projection from `FixedAlgebra hA` to the left
module operad that send the inert morphisms with target `m` to locally coCartesian edges
(`ModuleSections`). We evaluate such a section at the objects of the operad
(`ModuleSections.value`).

- `ModuleSections.areHomotopic_value`: transport along an inert morphism `x ⟶ m` sends the value at
  `x` to the value at `m`.
- `ModuleSections.comp_value_moduleVertex`: under the comparison with modules, the value at `m` is
  the underlying module.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (AreHomotopic baseChangeMap_fst IsCocartesianEdge IsCocartesianFibration
  IsLocallyCocartesianEdge evalAtVertex strictFiberSectionEvaluation)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra

open LeftModuleOperators

variable {X : SSet.{u}} {q : X ⟶ nerve LeftModuleOperators.{u}}
  {A : nerve FiberOrderedOperators.{u} ⟶ X} (hA : A ≫ q = associativeInclusion)

/-- The sections of `FixedAlgebra hA` that send the inert morphisms with target `m` to locally
coCartesian edges. -/
noncomputable abbrev ModuleSections : SSet.{u} :=
  HigherToposTheory.edgeCocartesianSections (FixedAlgebra.base hA) inertEdgesToModule

namespace ModuleSections

/-- The value of a section at an object of the left module operad, as an object of `X`. -/
noncomputable def value (s : (nerve LeftModuleOperators.{u}) _⦋0⦌) :
    ModuleSections hA ⟶ strictFiber q s :=
  (HigherToposTheory.edgeCocartesianSections (FixedAlgebra.base hA) inertEdgesToModule).ι ≫
    strictFiberSectionEvaluation (FixedAlgebra.base hA) s ≫ FixedAlgebra.fiberObject hA s

private noncomputable abbrev family :
    nerve LeftModuleOperators.{u} ⊗ ModuleSections hA ⟶ FixedAlgebra hA :=
  uncurry ((HigherToposTheory.edgeCocartesianSections (FixedAlgebra.base hA)
    inertEdgesToModule).ι ≫ pullback.fst _ _)

private theorem family_base : family hA ≫ FixedAlgebra.base hA = fst _ _ :=
  (sectionSpaceHomEquiv (FixedAlgebra.base hA) (𝟙 _) _
    (HigherToposTheory.edgeCocartesianSections _ _).ι).property.trans (Category.comp_id _)

private theorem value_fst (s : (nerve LeftModuleOperators.{u}) _⦋0⦌) :
    value hA s ≫ pullback.fst _ _ =
      lift (SSet.const s) (𝟙 _) ≫ family hA ≫ FixedAlgebra.object hA := by
  have h := HigherToposTheory.comp_strictFiberSectionEvaluation_fst (FixedAlgebra.base hA) s
    (HigherToposTheory.edgeCocartesianSections (FixedAlgebra.base hA) inertEdgesToModule).ι
  rw [value, Category.assoc, Category.assoc, baseChangeMap_fst, reassoc_of% h]
  rfl

variable [X.Quasicategory] (hq : IsCocartesianFibration q)
  (hX : IsInfinityOperad (q ≫ leftModuleOperad))

omit [X.Quasicategory] in
include hq in
private theorem areHomotopic_value_of_edge {s t : (nerve LeftModuleOperators.{u}) _⦋0⦌}
    (f : Edge s t) (hf : ∀ c : (ModuleSections hA) _⦋0⦌, IsCocartesianEdge q
      (SSet.yonedaEquiv.symm f.edge ≫ HigherToposTheory.sectionOfVertex (FixedAlgebra.base hA) c.1 ≫
        FixedAlgebra.object hA)) {F H} (hF : IsEdgeTransport q f F H) :
    AreHomotopic (value hA s ≫ F) (value hA t) := by
  refine areHomotopic_of_isCocartesianEdge hq (H := value hA _ ▷ _ ≫ H)
    (H' := lift (snd _ _ ≫ SSet.yonedaEquiv.symm f.edge) (fst _ _) ≫ family hA ≫
      FixedAlgebra.object hA) ?_ ?_ ?_ ?_ (fun c ↦ ?_) fun c ↦ ?_
  · have h : ι₀ ≫ lift (snd (ModuleSections hA) _ ≫ SSet.yonedaEquiv.symm f.edge)
        (fst _ _) = lift (SSet.const s) (𝟙 _) := by
      rw [comp_lift, ι₀_snd_edge, ι₀_fst]
    rw [ι₀_comp_assoc, hF.ι₀_comp, value_fst, reassoc_of% h]
  · rw [ι₁_comp_assoc, hF.ι₁_comp, Category.assoc]
  · have h : ι₁ ≫ lift (snd (ModuleSections hA) _ ≫ SSet.yonedaEquiv.symm f.edge)
        (fst _ _) = lift (SSet.const t) (𝟙 _) := by
      rw [comp_lift, ι₁_snd_edge, ι₁_fst]
    rw [value_fst, reassoc_of% h]
  · rw [Category.assoc, hF.comp_eq, whiskerRight_snd_assoc, Category.assoc, Category.assoc,
      FixedAlgebra.object_comp, family_base, lift_fst]
  · rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact hF.isCocartesianEdge _
  · have h : lift (SSet.const c) (𝟙 _) ≫ lift (snd (ModuleSections hA) _ ≫
        SSet.yonedaEquiv.symm f.edge) (fst _ _) ≫ family hA =
        SSet.yonedaEquiv.symm f.edge ≫
          HigherToposTheory.sectionOfVertex (FixedAlgebra.base hA) c.1 := by
      have h₁ : HigherToposTheory.sectionOfVertex (FixedAlgebra.base hA) c.1 =
          lift (𝟙 _) (SSet.const c) ≫ family hA := Fibrations.sectionOfVertex_app
        (FixedAlgebra.base hA) (HigherToposTheory.edgeCocartesianSections _ _).ι c
      rw [h₁, ← Category.assoc, ← Category.assoc]
      congr 1
    have h' := reassoc_of% h
    rw [h']
    exact hf c

include hq hX in
/-- The value of a section at `m` is the component of its value at `x` for each inert morphism from
`x` to `m`. -/
theorem areHomotopic_value {x : LeftModuleOperators.{u}} {g : x ⟶ moduleColor}
    (hg : FinitePointed.IsInert (projection.map g)) {F H}
    (hF : IsEdgeTransport q (operatorEdge g) F H) :
    AreHomotopic (value hA (ComposableArrows.mk₀ x) ≫ F) (value hA moduleVertex) := by
  refine areHomotopic_value_of_edge hA hq (operatorEdge g) (fun c ↦ ?_) hF
  rw [← Category.assoc]
  refine (FixedAlgebra.isLocallyCocartesianEdge_base_iff hA hq hX (operatorEdge g) _ ?_).1 ?_
  · rw [Category.assoc, HigherToposTheory.sectionOfVertex_comp, Category.comp_id]
  · exact (Fibrations.isCocartesianEdge_sectionEdge_iff _ _ _).1
      ((HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 c.2 _ ⟨x, g, hg, rfl⟩)

omit [X.Quasicategory] in
/-- If a map to the sections gives the inclusion of the left modules, then its value at `m` is the
underlying module. -/
theorem comp_value_moduleVertex {a : (LeftModuleAlgebras q) _⦋0⦌}
    (m : LeftModulesOver q a ⟶ ModuleSections hA)
    (hm : m ≫ (HigherToposTheory.edgeCocartesianSections _ _).ι ≫ pullback.fst _ _ ≫
        (ihom _).map (FixedAlgebra.object hA) =
      pullback.fst _ _ ≫ relativeAlgebraInclusion leftModuleOperad (𝟙 _) q) :
    m ≫ value hA moduleVertex = underlyingModuleOver q a := by
  have h (Y : SSet.{u}) (f : FixedAlgebra hA ⟶ Y) : evalAtVertex moduleVertex _ ≫ f =
      (ihom (nerve LeftModuleOperators.{u})).map f ≫ evalAtVertex moduleVertex Y := by
    rw [HigherToposTheory.comp_evalAtVertex, ← Category.id_comp ((ihom _).map f),
      uncurry_natural_right, ← Category.assoc, ← HigherToposTheory.comp_evalAtVertex,
      Category.id_comp]
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [value, Category.assoc, Category.assoc, Category.assoc, baseChangeMap_fst,
    Fibrations.strictFiberSectionEvaluation_fst_assoc, h, reassoc_of% hm, Category.assoc,
    underlyingModule_fst]

end ModuleSections

end HigherAlgebra
