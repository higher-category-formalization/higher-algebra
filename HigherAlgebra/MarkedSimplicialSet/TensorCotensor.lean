module

public import HigherAlgebra.MarkedSimplicialSet.Cofibrations
public import HigherAlgebra.MarkedSimplicialSet.TensorEnrichment
public import HigherAlgebra.SimplicialCategory.Cotensor
public import HigherToposTheory.Chapter3.SharpSimplicialCartesianModel

/-!
# Tensors and cotensors of marked simplicial sets with prescribed marked edges

The simplicial category `MarkedOver T` has tensors `X ⊗ K`, given by `MarkedOver.tensor`. If `T`
contains the degenerate edges, then it also has cotensors. The cotensor over `S` is
`sharpCotensorOver K Y`. The cotensor in `MarkedOver T` is obtained from it by `restrictMarking`,
which keeps only the marked edges with image in `T`.

* `MarkedOver.tensorHomEquiv_naturality_left`: naturality of `tensorHomEquiv` in the first object.
* `MarkedOver.tensorHomAdjunction`: the functor `K ↦ X ⊗ K` is left adjoint to `Y ↦ Map(X, Y)`.
* `MarkedOver.tensorCotensor`: the tensor and the cotensor of `MarkedOver T`.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite
open HigherToposTheory (MarkedSSet MarkedSSetOver SimplicialTensorCotensor)
open HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver

noncomputable section

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)}

/-- Restriction along a morphism `f : X ⟶ X'` on mapping spaces corresponds to composition with
`f ⊗ K`. -/
theorem tensorHomEquiv_naturality_left (K : SSet.{u}) {X X' : MarkedOver T} (f : X ⟶ X')
    (Y : MarkedOver T) (g : K ⟶ (X' ⟶[SSet.{u}] Y)) :
    tensorHomEquiv K X Y (g ≫ eHomWhiskerRight SSet.{u} f Y) =
      ((tensor T).map f).app K ≫ tensorHomEquiv K X' Y g := by
  have h : g ≫ eHomWhiskerRight SSet.{u} f Y =
      lift (toUnit K ≫ eHomEquiv SSet.{u} f) g ≫ eComp SSet.{u} X X' Y := by
    rw [eHomWhiskerRight, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ eComp SSet.{u} X X' Y) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
      simp
  have k : tensorDiag X K ≫ ((tensor T).map (tensorFst X K)).app K = 𝟙 _ := by
    apply hom_ext
    change lift (𝟙 (X.obj.left.obj ⊗ K)) (snd _ _) ≫ fst X.obj.left.obj K ▷ K = 𝟙 _
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h, tensorHomEquiv_lift_comp, tensorHomEquiv_eHomEquiv, Functor.map_comp, NatTrans.comp_app,
    Category.assoc, reassoc_of% k]

/-- The functor `K ↦ X ⊗ K` is left adjoint to the mapping space functor of `X`. -/
def tensorObjAdjunction (X : MarkedOver T) :
    (tensor T).obj X ⊣ (eHomFunctor SSet.{u} (MarkedOver T)).obj (op X) :=
  Adjunction.mkOfHomEquiv
    { homEquiv K Y := (tensorHomEquiv K X Y).symm
      homEquiv_naturality_left_symm j g := tensorHomEquiv_comp_left j X _ g
      homEquiv_naturality_right {K _ _} f g := (Equiv.symm_apply_eq _).2
        ((congrArg (· ≫ g) (Equiv.apply_symm_apply _ f)).symm.trans
          (tensorHomEquiv_comp_right K X _ g).symm) }

/-- The bijection of `tensorObjAdjunction` is the inverse of `tensorHomEquiv`. -/
theorem tensorObjAdjunction_homEquiv (X Y : MarkedOver T) (K : SSet.{u})
    (x : ((tensor T).obj X).obj K ⟶ Y) :
    (tensorObjAdjunction X).homEquiv K Y x = (tensorHomEquiv K X Y).symm x := by
  rw [tensorObjAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

variable (T) in
/-- The tensor and the mapping spaces of `MarkedOver T` are adjoint in two variables. -/
def tensorHomAdjunction : tensor T ⊣₂ eHomFunctor SSet.{u} (MarkedOver T) :=
  ParametrizedAdjunction.mk' tensorObjAdjunction fun {X Y} i {K Z} g ↦ by
    refine (tensorObjAdjunction_homEquiv _ _ _ _).trans ((Equiv.symm_apply_eq _).2 ?_)
    refine Eq.trans ?_ (tensorHomEquiv_naturality_left K i Z _).symm
    exact congrArg (((tensor T).map i).app K ≫ ·) ((Equiv.apply_symm_apply _ _).symm.trans
      (congrArg _ (tensorObjAdjunction_homEquiv _ _ _ g).symm))

/-- The map `Map(X ⊗ K, Y) ⟶ Map(X, Y) ^ K` given by the unit of `tensorHomAdjunction` is an
isomorphism. -/
theorem isIso_tensorComparison (X Y : MarkedOver T) (K : SSet.{u}) :
    IsIso (curry (((((tensorHomAdjunction T).adj X).unit.app K) ⊗ₘ
      𝟙 ((((tensor T).obj X).obj K) ⟶[SSet.{u}] Y)) ≫
        eComp SSet.{u} X (((tensor T).obj X).obj K) Y)) := by
  have h : ((tensorHomAdjunction T).adj X).unit.app K =
      tensorFamily X K ≫ (mappingSpaceIso X (((tensor T).obj X).obj K)).inv := by
    refine Eq.trans ?_ (tensorFamily_comp_mappingSpaceIso_inv X K).symm
    rw [← tensorObjAdjunction_homEquiv, Adjunction.homEquiv_id]
    rfl
  rw [h]
  exact isIso_curry_tensorFamily X Y K

/-- The tensor `X ⊗ K` agrees with the tensor of the library, where `K` is the left factor. -/
def tensorIso (K : SSet.{u}) :
    (tensor T).flip.obj K ⋙ (markedEdgesIn T).ι ≅
      (markedEdgesIn T).ι ⋙ (sharpTensorBifunctor S).obj K :=
  NatIso.ofComponents (fun X ↦ Over.isoMk (β_ X.obj.left (sharp.obj K)) (MarkedSSet.hom_ext <|
    (congrArg ((β_ X.obj.left.obj K).hom ≫ ·) (sharpTensor_obj_hom K X.obj)).trans
      (braiding_hom_snd_assoc _ _ _))) fun {X Y} f ↦ by
    apply Over.OverMorphism.ext
    exact BraidedCategory.braiding_naturality_left f.hom.left (sharp.obj K)

/-- The cotensor with `K` is right adjoint to the functor `X ↦ X ⊗ K`. -/
def cotensorObjAdjunction (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T) (K : SSet.{u}) :
    (tensor T).flip.obj K ⊣
      (markedEdgesIn T).ι ⋙ sharpCotensorFunctor S K ⋙ restrictMarking hT :=
  ((restrictMarkingAdjunction hT).comp (sharpTensorCotensorAdjunction S K)).restrictFullyFaithful
    (.id _) (markedEdgesIn T).fullyFaithfulι
      ((Functor.leftUnitor _).trans (tensorIso K).symm) (Functor.rightUnitor _).symm

/-- If `T` contains the degenerate edges, then `MarkedOver T` has tensors and cotensors. -/
def tensorCotensor (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T) :
    SimplicialTensorCotensor (C := MarkedOver T) :=
  .ofAdjunctions (cotensorObjAdjunction hT) (tensorHomAdjunction T) isIso_tensorComparison

end

end HigherAlgebra.MarkedOver
