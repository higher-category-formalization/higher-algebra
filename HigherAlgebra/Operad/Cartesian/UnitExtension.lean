module

public import HigherAlgebra.Operad.Cartesian.FinalUnit
public import HigherToposTheory.Chapter6.AdjunctionCounits
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherAlgebra.Quasicategories.AdjointableSquares
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Quasicategory.CartesianEdgeMappingSpaces
import HigherAlgebra.Quasicategory.CartesianHomotopyExtension
import HigherAlgebra.Quasicategory.ColocalizingTransformation
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import HigherToposTheory.Chapter7.LeftAdjointableSquares

/-!
# Adding a final unit to the components of an object

Let `p : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category with a final unit. We construct a functor
from `X` to itself that adds a unit to the components of each object, together with a natural
transformation to the identity that forgets this unit (`HasFinalUnit.exists_unitExtension`). In the
homotopy category this gives the data of `AdjoinsUnit` (`HasFinalUnit.adjoinsUnit`).
-/

public section

open CategoryTheory HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory Limits
  MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (IsCartesianEdge IsCocartesianEdge IsCocartesianFibration nerveEdge
  nerveNatTransCylinder)
open HigherToposTheory.SliceClassification (homEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}

omit [X.Quasicategory] in
/-- The component of the cylinder of a natural transformation at an object over `N`. -/
theorem lift_const_whiskerRight_nerveNatTransCylinder
    {F G : FinitePointed.{u} ⥤ FinitePointed.{u}} (α : F ⟶ G) {y : X _⦋0⦌} {N : FinitePointed.{u}}
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) :
    lift (SSet.const y) (𝟙 _) ≫ p ▷ Δ[1] ≫ nerveNatTransCylinder α = nerveEdge (α.app N) := by
  have h : lift (SSet.const y) (𝟙 _) ≫ p ▷ Δ[1] =
      lift (SSet.const (ComposableArrows.mk₀ N)) (𝟙 (Δ[1] : SSet.{u})) := by
    rw [CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp, hy]
  rw [reassoc_of% h]
  refine SSet.yonedaEquiv.injective ?_
  exact (HigherToposTheory.WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder α
    (ComposableArrows.mk₀ N)).trans (Equiv.apply_symm_apply _ _).symm

/-- Suppose that the unit is final. There is a functor `R` from `X` to itself over the functor
`adjoinLast`, with a natural transformation from `R` to the identity that lies over `adjoinLastToId`
and has Cartesian components. The functor adds a unit to the components of each object. The
transformation can be prescribed on a simplicial subset. -/
theorem HasFinalUnit.exists_unitExtension (h : HasFinalUnit p)
    (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p) {A : SSet.{u}} (j : A ⟶ X) [Mono j]
    {t : A ⟶ X} (K₀ : SSet.Homotopy t j)
    (hK₀ : K₀.h ≫ p = j ▷ Δ[1] ≫ p ▷ Δ[1] ≫ nerveNatTransCylinder adjoinLastToId)
    (hK₀' : ∀ a, IsCartesianEdge p (SSet.yonedaEquiv.symm (homEdge K₀ a).edge)) :
    ∃ (R : X ⟶ X) (K : SSet.Homotopy R (𝟙 X)), j ≫ R = t ∧
      K.h ≫ p = p ▷ Δ[1] ≫ nerveNatTransCylinder adjoinLastToId ∧
      ∀ y, IsCartesianEdge p (SSet.yonedaEquiv.symm (homEdge K y).edge) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  have hN (y : X _⦋0⦌) : ∃ N, p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N :=
    ComposableArrows.mk₀_surjective _
  let T : Set ((Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) :=
    {e | (∃ s, e = SSet.const s) ∨ ∃ N, e = nerveEdge (adjoinLastToId.app N)}
  have hT (y : X _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve) (he : e ∈ T)
      (hy : stdSimplex.δ 0 ≫ e = SSet.const (p.app (op ⦋0⦌) y)) :
      ∃ e' : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e' ∧
        stdSimplex.δ 0 ≫ e' = SSet.const y ∧ e' ≫ p = e := by
    obtain ⟨s, rfl⟩ | ⟨N, rfl⟩ := he
    · obtain rfl : s = p.app (op ⦋0⦌) y := by
        rw [SSet.comp_const] at hy
        have h₁ := congrArg SSet.yonedaEquiv hy
        rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h₁
      exact ⟨SSet.const y, HigherToposTheory.isPCartesianEdge_const p y, SSet.comp_const _ _,
        SSet.const_comp _ _⟩
    · have hy' : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N := by
        have h₁ := congrArg SSet.yonedaEquiv
          (hy.symm.trans (nerve.edgeMk (adjoinLastToId.app N)).δ_zero_yonedaEquiv_symm)
        rw [SSet.yonedaEquiv_const] at h₁
        exact h₁.trans (Equiv.apply_symm_apply _ _)
      obtain ⟨x, -, e, -, he, he', -⟩ := h.exists_isCartesianEdge_adjoinLastToId hp hop hy'
      exact ⟨_, he', e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y),
        (symm_edge_comp_eq_nerveEdge_iff e _).2 he.1⟩
  have hb (y : X _⦋0⦌) :
      lift (SSet.const y) (𝟙 _) ≫ p ▷ Δ[1] ≫ nerveNatTransCylinder adjoinLastToId ∈ T := by
    obtain ⟨N, hN⟩ := hN y
    exact .inr ⟨N, lift_const_whiskerRight_nerveNatTransCylinder adjoinLastToId hN⟩
  have hf : 𝟙 X ≫ p = ι₁ ≫ p ▷ Δ[1] ≫ nerveNatTransCylinder adjoinLastToId := by
    rw [← Category.assoc, ι₁_comp, Category.assoc, HigherToposTheory.ι₁_nerveNatTransCylinder]
    exact (Category.id_comp p).trans (Category.comp_id p).symm
  obtain ⟨L, hL, hL₁, hL₂, hL'⟩ := exists_extension_isCartesianEdge (p := p) (T := T)
    (fun s ↦ .inl ⟨s, rfl⟩) hT j (p ▷ Δ[1] ≫ nerveNatTransCylinder adjoinLastToId) hb (𝟙 X) hf
    K₀.h hK₀ (K₀.h₁.trans (Category.comp_id j).symm) fun a ↦ by
      rw [← HigherToposTheory.SliceClassification.homEdge_yoneda]
      exact hK₀' a
  obtain ⟨K, hK⟩ : ∃ K : SSet.Homotopy (ι₀ ≫ L) (𝟙 X), K.h = L :=
    ⟨homotopyOfCylinder L rfl hL₁, rfl⟩
  refine ⟨_, K, by rw [← K₀.h₀, ← hL₂, ← ι₀_comp_assoc], by rw [hK, hL], fun y ↦ ?_⟩
  rw [HigherToposTheory.SliceClassification.homEdge_yoneda, hK]
  exact hL' y

/-- The natural transformation from `R` to the identity on homotopy categories. -/
noncomputable def toIdOfHomotopy {R : X ⟶ X} (K : SSet.Homotopy R (𝟙 X)) :
    mapHomotopyCategory R ⟶ 𝟭 X.HomotopyCategory :=
  HigherToposTheory.homotopyNatTransOfHomotopy K ≫
    eqToHom (congrArg Cat.Hom.toFunctor (hoFunctor.map_id X))

/-- The components of `toIdOfHomotopy K` are the classes of the components of `K`. -/
theorem toIdOfHomotopy_app {R : X ⟶ X} (K : SSet.Homotopy R (𝟙 X)) (x : X _⦋0⦌) :
    (toIdOfHomotopy K).app (HomotopyCategory.mk x) = homMk (homEdge K x) := by
  rw [toIdOfHomotopy, NatTrans.comp_app, HigherToposTheory.homotopyNatTransOfHomotopy_app,
    eqToHom_app]
  exact Category.comp_id (homMk (homEdge K x))

/-- The component of `K` at `y` is isomorphic to a coCartesian edge whose source has a unit as last
component. -/
private theorem HasFinalUnit.exists_iso_unitExtension (h : HasFinalUnit p)
    (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p) {R : X ⟶ X}
    {K : SSet.Homotopy R (𝟙 X)}
    (hK : K.h ≫ p = p ▷ Δ[1] ≫ nerveNatTransCylinder adjoinLastToId)
    (hK' : ∀ y, IsCartesianEdge p (SSet.yonedaEquiv.symm (homEdge K y).edge)) (y : X _⦋0⦌) :
    let N := (homotopyCategoryToBase p).obj (.mk y)
    ∃ (x u : X _⦋0⦌) (k : Edge (R.app (op ⦋0⦌) y) x) (e : Edge x y) (d : Edge x u),
      IsIso (homMk k) ∧ (homotopyCategoryToBase p).IsHomLift (𝟙 (adjoinLast.obj N)) (homMk k) ∧
      IsCocartesianLift p e (adjoinLastToId.app N) ∧
      IsCocartesianLift p d (ρ (adjoinLast.obj N) ⟨Fin.last _⟩) ∧
      IsUnitObject (homotopyCategoryToBase p) (HomotopyCategory.mk u) ∧
      homMk k ≫ homMk e = homMk (homEdge K y) := by
  intro N
  have hN : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N := homotopyCategoryToBase_obj_eq_iff.1 rfl
  obtain ⟨x, u, e, d, he, he', hd, hu⟩ := h.exists_isCartesianEdge_adjoinLastToId hp hop hN
  have hy := (symm_edge_comp_eq_nerveEdge_iff (homEdge K y) (adjoinLastToId.app N)).1 (by
    rw [HigherToposTheory.SliceClassification.homEdge_yoneda, Category.assoc, hK]
    exact lift_const_whiskerRight_nerveNatTransCylinder _ hN)
  obtain ⟨k, hk, hk', hke⟩ := exists_isIso_homMk_of_isCartesianEdge hy he.1 (hK' y) he'
  exact ⟨x, u, k, e, d, hk', isHomLift_homMk_iff.2 hk, he, hd, hu, hke⟩

/-- The functor `R` with the natural transformation `K` to the identity adds a unit to the
components of each object of the homotopy category. -/
theorem HasFinalUnit.adjoinsUnit (h : HasFinalUnit p) (hp : IsCocartesianFibration p)
    (hop : IsInfinityOperad p) {R : X ⟶ X} {K : SSet.Homotopy R (𝟙 X)}
    (hK : K.h ≫ p = p ▷ Δ[1] ≫ nerveNatTransCylinder adjoinLastToId)
    (hK' : ∀ y, IsCartesianEdge p (SSet.yonedaEquiv.symm (homEdge K y).edge)) :
    AdjoinsUnit (homotopyCategoryToBase p) (mapHomotopyCategory R) (toIdOfHomotopy K) where
  isHomLift_map {s t} g := by
    induction s using HomotopyCategory.rec with | mk x => ?_
    induction t using HomotopyCategory.rec with | mk y => ?_
    obtain ⟨e, rfl⟩ : ∃ e, homMk e = g :=
      LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
    have he : EdgeOver p e ((homotopyCategoryToBase p).map (homMk e)) :=
      isHomLift_homMk_iff.1 inferInstance
    have hR : R ≫ p = p ≫ nerveMap adjoinLast := by
      rw [← K.h₀, Category.assoc, hK, ← Category.assoc, ι₀_comp, Category.assoc,
        HigherToposTheory.ι₀_nerveNatTransCylinder]
    rw [mapHomotopyCategory_map_homMk]
    refine isHomLift_homMk_iff.2 (?_ : p.app (op ⦋1⦌) (R.app (op ⦋1⦌) e.edge) = _)
    refine (congrArg (fun F : X ⟶ FinitePointed.nerve.{u} ↦ F.app (op ⦋1⦌) e.edge) hR).trans ?_
    refine (congrArg ((nerveMap adjoinLast).app (op ⦋1⦌)) he).trans ?_
    exact nerveMap_app_mk₁ _ _
  isStronglyCocartesian_app s := by
    induction s using HomotopyCategory.rec with | mk y => ?_
    obtain ⟨x, u, k, e, d, hk, hk', he, -, -, hke⟩ := h.exists_iso_unitExtension hp hop hK hK' y
    have h₁ := Functor.IsStronglyCocartesian.of_isIso (homotopyCategoryToBase p)
      (𝟙 (adjoinLast.obj ((homotopyCategoryToBase p).obj (.mk y)))) (homMk k)
    have h₂ := he.isStronglyCocartesian_homMk
    rw [toIdOfHomotopy_app, ← hke, ← Category.id_comp (adjoinLastToId.app _)]
    exact Functor.IsStronglyCocartesian.comp (p := homotopyCategoryToBase p)
      (f := 𝟙 (adjoinLast.obj ((homotopyCategoryToBase p).obj (.mk y))))
      (φ := homMk k)
  exists_isUnitObject s := by
    induction s using HomotopyCategory.rec with | mk y => ?_
    obtain ⟨x, u, k, e, d, hk, hk', -, hd, hu, -⟩ := h.exists_iso_unitExtension hp hop hK hK' y
    have h₁ := Functor.IsStronglyCocartesian.of_isIso (homotopyCategoryToBase p)
      (𝟙 (adjoinLast.obj ((homotopyCategoryToBase p).obj (.mk y)))) (homMk k)
    have h₂ := hd.isStronglyCocartesian_homMk
    refine ⟨.mk u, homMk k ≫ homMk d, ?_, hu⟩
    rw [← Category.id_comp (ρ _ _)]
    exact Functor.IsStronglyCocartesian.comp (p := homotopyCategoryToBase p)
      (f := 𝟙 (adjoinLast.obj ((homotopyCategoryToBase p).obj (.mk y))))
      (φ := homMk k)

end HigherAlgebra.Operad
