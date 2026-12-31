module

public import HigherAlgebra.GappedObjects.SpectralObject
public import HigherAlgebra.Quasicategories.TransformationComponents

/-!
# Transformations of gapped objects

Let `F` and `F'` be functors on the pairs `i ≤ j` in a partially ordered set, with values in a
quasicategory, and let `θ` be a morphism from `F` to `F'` in the homotopy category of functors. The
components of `θ` commute with the morphisms between the values. If `F` is a gapped object, then
they also commute with the boundary maps of `F` and `F'`, because `θ` gives maps between the cofiber
sequences. So `θ` gives a map between the spectral objects of `F` and `F'`, and this map is an
isomorphism if `θ` is one. We also show that restriction along an order-preserving map does not
change the boundary maps.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory Opposite
open HigherToposTheory HigherAlgebra.Stable
open CartesianMonoidalCategory (lift)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra

/-- A morphism between functors gives a map between the images of a square. Its values at 00 and 11
are components of the morphism. -/
theorem Limits.hasSquareMap_natTransComponent {K C : SSet.{u}} [C.Quasicategory] {f g : K ⟶ C}
    (θ : functorHomotopyObj f ⟶ functorHomotopyObj g) (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K) :
    HasSquareMap (SSet.functionSpaceVertexEquiv _ C (τ ≫ f))
      (SSet.functionSpaceVertexEquiv _ C (τ ≫ g))
      (natTransComponent θ (τ.app (op ⦋0⦌) (squareShapeVertex 0 0)))
      (natTransComponent θ (τ.app (op ⦋0⦌) (squareShapeVertex 1 1))) := by
  obtain ⟨H, rfl⟩ := exists_natTransHom_eq θ
  have key (a : Fin 2) : Represents (lift (SSet.const (squareShapeVertex a a)) (𝟙 _) ≫
      τ ▷ Δ[1] ≫ H.h) (natTransComponent (natTransHom H)
        (τ.app (op ⦋0⦌) (squareShapeVertex a a))) := by
    rw [natTransComponent_natTransHom]
    refine ⟨_, (homEdge_yoneda H _).trans ?_, rfl⟩
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
  refine hasSquareMap_iff_exists_represents.2 ⟨τ ▷ Δ[1] ≫ H.h, ?_, ?_, key 0, key 1⟩
  · rw [SSet.ι₀_comp_assoc]
    exact congrArg (τ ≫ ·) H.h₀
  · rw [SSet.ι₁_comp_assoc]
    exact congrArg (τ ≫ ·) H.h₁

namespace GappedObjects

variable {I J : Type u} [PartialOrder I] [PartialOrder J] {C : SSet.{u}} [C.Quasicategory]
  {F F' : nerve (OrderedPairs I) ⟶ C} (θ : functorHomotopyObj F ⟶ functorHomotopyObj F')

/-- The components of a morphism between functors on pairs commute with the morphisms between the
values. -/
theorem valueHom_comp_natTransComponent {p q : OrderedPairs I} (h : p ≤ q) :
    valueHom F h ≫ natTransComponent θ (nerveEquiv.symm q) =
      natTransComponent θ (nerveEquiv.symm p) ≫ valueHom F' h :=
  natTransComponent_naturality θ (homMk (nerve.edgeMk (homOfLE h)))

variable {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} {i j k : I} {hij : i ≤ j} {hjk : j ≤ k}

/-- The components of a morphism between functors on pairs commute with the boundary maps, if the
source is a gapped object. -/
theorem IsGapped.natTransComponent_comp_eq (hF : IsGapped F) (hσ : IsSuspensionSection σ) {d d'}
    (h : IsBoundary σ F hij hjk d) (h' : IsBoundary σ F' hij hjk d') :
    natTransComponent θ (OrderedPairs.vertex hjk) ≫ d' =
      d ≫ (mapHomotopyCategory (suspension σ)).map
        (natTransComponent θ (OrderedPairs.vertex hij)) :=
  IsBoundaryMap.comp_eq_comp ((isGapped_iff_isCofiberSequence F).1 hF i j k hij hjk)
    (hσ.isSuspensionSquare _).toIsZeroSquare h h'
    (hasSquareMap_natTransComponent θ (OrderedPairs.square hij hjk)) (hσ.hasSquareMap _)

omit [C.Quasicategory] in
/-- The boundary maps of the restriction of `F` along an order-preserving map are boundary maps of
`F`. -/
theorem isBoundary_map_iff (f : J →o I) {i j k : J} (hij : i ≤ j) (hjk : j ≤ k) {d} :
    IsBoundary σ (OrderedPairs.map f ≫ F) hij hjk d ↔
      IsBoundary σ F (f.monotone hij) (f.monotone hjk) d := by
  have e : cornerSquare (OrderedPairs.map f ≫ F) hij hjk =
      cornerSquare F (f.monotone hij) (f.monotone hjk) := by
    rw [cornerSquare_eq, cornerSquare_eq, ← Category.assoc, OrderedPairs.square_map]
  exact iff_of_eq (congrArg (fun A ↦ IsBoundaryMap _ A _ d) e)

/-! ### Maps of spectral objects -/

section SpectralObject

variable [Preadditive C.HomotopyCategory] [HasZeroObject C.HomotopyCategory]
  [HasShift C.HomotopyCategory ℤ] [∀ n : ℤ, (shiftFunctor C.HomotopyCategory n).Additive]
  [Pretriangulated C.HomotopyCategory]
  {e : shiftFunctor C.HomotopyCategory (1 : ℤ) ≅ mapHomotopyCategory (suspension σ)}
  (hF : IsGapped F) (hF' : IsGapped F') (hσ : IsSuspensionSection σ)
  (H : IsSuspensionTriangulation σ e)
  {d : ∀ a b : OrderedPairs I, a.1.2 = b.1.1 → (mk (F.app _ (nerveEquiv.symm b)) ⟶
    (mapHomotopyCategory (suspension σ)).obj (mk (F.app _ (nerveEquiv.symm a))))}
  (hd : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k),
    IsBoundary σ F hij hjk (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl))
  {d' : ∀ a b : OrderedPairs I, a.1.2 = b.1.1 → (mk (F'.app _ (nerveEquiv.symm b)) ⟶
    (mapHomotopyCategory (suspension σ)).obj (mk (F'.app _ (nerveEquiv.symm a))))}
  (hd' : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k),
    IsBoundary σ F' hij hjk (d' ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl))

/-- A morphism of the homotopy category of functors between two gapped objects gives a map between
their spectral objects. -/
@[expose] noncomputable def IsGapped.spectralObjectMap :
    hF.spectralObject hσ H d hd ⟶ hF'.spectralObject hσ H d' hd' where
  hom :=
    { app D := natTransComponent θ (nerveEquiv.symm ((OrderedPairs.ofArrow I).obj D))
      naturality D D' φ := valueHom_comp_natTransComponent θ
        (leOfHom ((OrderedPairs.ofArrow I).map φ)) }
  comm {i j k} f g := by
    have h := hF.natTransComponent_comp_eq θ hσ (hd (leOfHom f) (leOfHom g))
      (hd' (leOfHom f) (leOfHom g))
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine Eq.trans ?_ (congrArg (· ≫ e.inv.app _) h.symm)
    exact (congrArg (_ ≫ ·) (e.inv.naturality _).symm).trans (Category.assoc _ _ _).symm

/-- An isomorphism of the homotopy category of functors between two gapped objects gives an
isomorphism between their spectral objects. -/
@[expose] noncomputable def IsGapped.spectralObjectIso [IsIso θ] :
    hF.spectralObject hσ H d hd ≅ hF'.spectralObject hσ H d' hd' where
  hom := hF.spectralObjectMap θ hF' hσ H hd hd'
  inv := hF'.spectralObjectMap (inv θ) hF hσ H hd' hd
  hom_inv_id := Triangulated.SpectralObject.hom_ext (NatTrans.ext (funext fun _ ↦
    (natTransComponent_comp θ (inv θ) _).symm.trans ((congrArg (natTransComponent · _)
      (IsIso.hom_inv_id θ)).trans (natTransComponent_id F _))))
  inv_hom_id := Triangulated.SpectralObject.hom_ext (NatTrans.ext (funext fun _ ↦
    (natTransComponent_comp (inv θ) θ _).symm.trans ((congrArg (natTransComponent · _)
      (IsIso.inv_hom_id θ)).trans (natTransComponent_id F' _))))

end SpectralObject

end GappedObjects

end HigherAlgebra
