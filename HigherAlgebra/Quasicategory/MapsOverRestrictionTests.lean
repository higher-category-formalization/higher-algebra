module

public import HigherAlgebra.Quasicategory.MapsOverFiberwiseDiagrams
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter6.ToposSectionProperties
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence

/-!
# A core test for restriction over a base

Given a map over a base, consider the restriction functor between two full subcategories of maps
into a fixed inner fibration. It is a categorical equivalence if and only if for each shape the
corresponding restriction into diagrams in the fibers induces a homotopy equivalence on cores.
The key compatibility is the naturality of the exchange of variables in the source of the maps.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (evalAtVertex quasicategory_of_iso)
open HigherToposTheory.CoefficientSheafIntersection (functorSwapHom swapTensor
  uncurry_uncurry_comp_functorSwapHom)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A B X S K : SSet.{u}} {p : X ⟶ S}

private theorem functorSwapHom_precomp (k : A ⟶ B) (K X : SSet.{u}) :
    (pre k).app ((ihom K).obj X) ≫ functorSwapHom A K X =
      functorSwapHom B K X ≫ (ihom K).map ((pre k).app X) := by
  let Z := (ihom B).obj ((ihom K).obj X)
  have nat : swapTensor A K Z ≫ (K ◁ (k ▷ Z)) =
      (k ▷ (K ⊗ Z)) ≫ swapTensor B K Z := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [swapTensor]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [swapTensor]
  apply uncurry_injective
  apply uncurry_injective
  have h : uncurry ((pre k).app ((ihom K).obj X)) = k ▷ Z ≫ uncurry (𝟙 Z) := by
    rw [← uncurry_pre_app, Category.id_comp]
  rw [uncurry_uncurry_comp_functorSwapHom, h, uncurry_natural_left,
    uncurry_natural_right, uncurry_pre_app, ← Category.id_comp (functorSwapHom B K X),
    uncurry_uncurry_comp_functorSwapHom, ← Category.assoc, nat, Category.assoc]

/-- A map to a diagram in the fibers has a property pointwise if evaluating at
each vertex of the shape gives a map with the property. -/
@[expose] def mapsOverPointwise (K : SSet.{u}) (p : X ⟶ S) (P : (A ⟶ X) → Prop)
    (F : A ⟶ fiberwiseDiagrams K p) : Prop :=
  ∀ k : K _⦋0⦌, P (F ≫ fiberwiseDiagrams.ι K p ≫ evalAtVertex k X)

variable {a : A ⟶ S} {b : B ⟶ S} {P : (A ⟶ X) → Prop} {Q : (B ⟶ X) → Prop}
    {k : A ⟶ B}
    {θ : (mapsOverSubcomplex b p Q : SSet.{u}) ⟶ (mapsOverSubcomplex a p P : SSet.{u})}

private theorem restriction_preserves_property
    (hθ : θ ≫ mapsOverInclusion a p P = mapsOverInclusion b p Q ≫ (pre k).app X)
    (F : B ⟶ X) (hF : F ≫ p = b) (hQ : Q F) : P (k ≫ F) := by
  obtain ⟨x, hx, -⟩ := exists_mapsOverInclusion_app_eq F hF hQ
  have h := prop_of_mapsOverSubcomplex (θ.app (op ⦋0⦌) x)
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hθ, NatTrans.comp_app,
    ConcreteCategory.comp_apply, hx,
    functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply] at h
  exact h

private theorem restriction_square (K : SSet.{u})
    (hθ : θ ≫ mapsOverInclusion a p P = mapsOverInclusion b p Q ≫ (pre k).app X)
    {ψ : (mapsOverSubcomplex b (fiberwiseDiagrams.proj K p) (mapsOverPointwise K p Q) :
      SSet.{u}) ⟶ (mapsOverSubcomplex a (fiberwiseDiagrams.proj K p) (mapsOverPointwise K p P) :
        SSet.{u})}
    (hψ : ψ ≫ mapsOverInclusion a (fiberwiseDiagrams.proj K p) (mapsOverPointwise K p P) =
      mapsOverInclusion b (fiberwiseDiagrams.proj K p) (mapsOverPointwise K p Q) ≫
        (pre k).app (fiberwiseDiagrams K p)) :
    Nonempty (Arrow.mk ψ ≅ Arrow.mk ((ihom K).map θ)) := by
  obtain ⟨i, hi⟩ := exists_iso_mapsOverSubcomplex_fiberwiseDiagrams
    (a := b) (p := p) (Q := mapsOverPointwise K p Q) (Q' := Q) (fun _ _ ↦ Iff.rfl)
  obtain ⟨j, hj⟩ := exists_iso_mapsOverSubcomplex_fiberwiseDiagrams
    (a := a) (p := p) (Q := mapsOverPointwise K p P) (Q' := P) (fun _ _ ↦ Iff.rfl)
  refine ⟨Arrow.isoMk i j ?_⟩
  change i.hom ≫ (ihom K).map θ = ψ ≫ j.hom
  rw [← cancel_mono ((ihom K).map (mapsOverInclusion a p P)), Category.assoc,
    ← Functor.map_comp, hθ, Functor.map_comp, reassoc_of% hi, Category.assoc, hj,
    reassoc_of% hψ, ← (pre k).naturality_assoc (fiberwiseDiagrams.ι K p),
    functorSwapHom_precomp]

/-- A restriction between full subcategories of maps over a base is a categorical equivalence
if and only if for every shape `K`, the corresponding restriction into diagrams in the fibers
induces a homotopy equivalence of cores. Both properties of maps are tested at the vertices of
`K`. The equations with the inclusions specify the restriction on all simplices. -/
theorem categoricalEquivalences_iff_mapsOverRestrictionCoreTests [InnerFibration p]
    (hk : k ≫ b = a)
    (hθ : θ ≫ mapsOverInclusion a p P = mapsOverInclusion b p Q ≫ (pre k).app X) :
    categoricalEquivalences θ ↔ ∀ K : SSet.{u},
      let q := fiberwiseDiagrams.proj K p
      let U := mapsOverPointwise K p P
      let V := mapsOverPointwise K p Q
      ∃ ψ : (mapsOverSubcomplex b q V : SSet.{u}) ⟶ (mapsOverSubcomplex a q U : SSet.{u}),
        ψ ≫ mapsOverInclusion a q U =
          mapsOverInclusion b q V ≫ (pre k).app (fiberwiseDiagrams K p) ∧
        HasSimplicialHomotopyInverse (equivalenceCoreMap ψ) := by
  have := quasicategory_mapsOverSubcomplex a p P
  have := quasicategory_mapsOverSubcomplex b p Q
  constructor
  · intro h K q U V
    obtain ⟨ψ, hψ⟩ := exists_mapsOverSubcomplex_precomp (p := q) (Q := V) (Q' := U) k hk
      (fun F hF hf t ↦ by
        rw [Category.assoc]
        exact restriction_preserves_property hθ _ (by
          rw [Category.assoc, fiberwiseDiagrams.ι_evalAtVertex_comp]
          exact hF) (hf t))
    obtain ⟨e⟩ := restriction_square K hθ hψ
    have : (mapsOverSubcomplex b q V : SSet.{u}).Quasicategory :=
      quasicategory_of_iso (Y := (ihom K).obj (mapsOverSubcomplex b p Q : SSet.{u}))
        (Arrow.leftFunc.mapIso e)
    have : (mapsOverSubcomplex a q U : SSet.{u}).Quasicategory :=
      quasicategory_of_iso (Y := (ihom K).obj (mapsOverSubcomplex a p P : SSet.{u}))
        (Arrow.rightFunc.mapIso e)
    exact ⟨ψ, hψ, hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
      ((categoricalEquivalences.arrow_mk_iso_iff e).2 (h.ihom_map K))⟩
  · intro tests
    have test (K : SSet.{u}) : HigherToposTheory.simplicialGeometricWeakEquivalences
        (equivalenceCoreMap ((ihom K).map θ)) := by
      obtain ⟨ψ, hψ, he⟩ := tests K
      obtain ⟨e⟩ := restriction_square K hθ hψ
      exact (HigherToposTheory.simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
        (equivalenceCoreFunctor.mapArrow.mapIso e)).1
          (HigherToposTheory.simplicialGeometricWeakEquivalences_of_homotopyInverse he)
    exact (HigherToposTheory.categoricalEquivalences_iff_coreCotensorTests θ).2
      ⟨fun _ ↦ test _, fun _ ↦ test _⟩

end HigherAlgebra.Quasicategory
