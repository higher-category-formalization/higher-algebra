module

public import HigherAlgebra.DGCategory.Nerve.ChainComplexes
public import HigherAlgebra.DGCategory.Nerve.FullChainComplexes
public import HigherAlgebra.DGCategory.Nerve.OrdinaryNerve
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import HigherAlgebra.DGCategory.ChainComplexCylinder
import HigherAlgebra.DGCategory.Nerve.ChainComplexesUnderlying
import HigherAlgebra.DGCategory.Nerve.ComplexHomotopyCategory
import HigherAlgebra.DGCategory.Nerve.CylinderLocalization
import HigherAlgebra.DGCategory.Nerve.Quasicategory
import HigherAlgebra.GrothendieckAbelian.QuasiIsoLocality
import HigherAlgebra.Localization.Composition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.Localizations

/-!
# The derived ∞-category as a localization of the category of chain complexes

Let `A` be a Grothendieck abelian category. Let `M'` be the differential graded nerve of all chain
complexes in `A`, and let `M` be that of the complexes that are fibrant in the injective model
structure. The inclusion `j : M ⟶ M'` has a left adjoint `L`. We show the following.

* `L` inverts an edge of `M'` if and only if its chain map is a quasi-isomorphism.
* `L` is the localization of `M'` at the quasi-isomorphisms.
* The composite of `L` with the strict map `g` from the nerve of the ordinary category of chain
  complexes to `M'` is the localization of this nerve at the quasi-isomorphisms.

The homotopy category of `M'` is a full subcategory of the homotopy category of chain complexes. A
left adjoint of a fully faithful functor inverts exactly the morphisms that are local for the
objects in the image of that functor. Here these objects are the fibrant complexes, and the local
morphisms are the classes of quasi-isomorphisms. This gives the first statement. The second follows
because `L` is the localization at the edges that it inverts. For the third, `g` is the localization
at the chain homotopy equivalences, which are quasi-isomorphisms, and every edge of `M'` comes from
a chain map.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open HigherAlgebra.DGCategory HigherAlgebra.DGNerve HigherAlgebra.Localization
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial ZeroObject

universe w v u

namespace HigherAlgebra.GrothendieckAbelian

variable {A : Type u} [Category.{v} A]

section Preadditive

variable [Preadditive A]

/-- The homotopy category of the differential graded nerve of all chain complexes has a fully
faithful functor to the homotopy category of chain complexes. It sends an edge to the homotopy class
of its chain map. -/
private theorem exists_functor_homotopyCategory (M : (chainComplexDGCategory A).NerveModel) :
    ∃ F : M.toSSet.HomotopyCategory ⥤ HomotopyCategory A (.down ℤ), F.Full ∧ F.Faithful ∧
      (∀ s : M.toSSet _⦋0⦌, F.obj (mk s) = (HomotopyCategory.quotient A _).obj (M.vertex s)) ∧
      ∀ (s t : M.toSSet _⦋0⦌) (E : M.toSSet.Edge s t), Arrow.mk (F.map (homMk E)) =
        Arrow.mk ((HomotopyCategory.quotient A _).map (M.edgeEquivChainMap s t E)) := by
  let P : ObjectProperty (ChainComplex A ℤ) := fun _ => True
  let e (n : ℕ) : (chainComplexDGCategory A).Family n ≃
      (fullChainComplexDGCategory P).Family n :=
    { toFun := fun y => ⟨fun i => ⟨y.1 i, trivial⟩, fun I {_ _ _} h => y.2 I h⟩
      invFun := ofInduced
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let M' : (fullChainComplexDGCategory P).NerveModel :=
    ⟨M.toSSet, fun n => (M.equiv n).trans (Equiv.subtypeEquiv (e n) fun _ => Iff.rfl),
      fun m n α s => congrArg (e m) (M.equiv_map m n α s)⟩
  obtain ⟨F, hF, hF', -, hobj, -, hmap⟩ := M'.exists_functor_homotopyCategory_of_chainComplexes
  refine ⟨F, hF, hF', hobj, fun s t E => (hmap s t E).trans ?_⟩
  have h : (ComposableArrows.mk₁ (M'.edgeEquivFullChainMap s t E).hom :
      ComposableArrows (ChainComplex A ℤ) 1) =
      ComposableArrows.mk₁ (M.edgeEquivChainMap s t E) := by
    refine ofComposableArrows_injective (D := chainComplexDGCategory A) chainMapEquivZeroCycles
      (Eq.trans ?_ (M.equiv_edge_eq_ofComposableArrows E))
    refine Eq.trans ?_
      (congrArg ofInduced (M'.equiv_edge_eq_ofComposableArrows_fullChainMap E)).symm
    have h : ComposableArrows.mk₁ (M'.edgeEquivFullChainMap s t E).hom =
        (P.ι.mapComposableArrows 1).obj (ComposableArrows.mk₁ (M'.edgeEquivFullChainMap s t E)) :=
      ComposableArrows.ext₁ rfl rfl (by simp)
    exact congrArg (ofComposableArrows (D := chainComplexDGCategory A) chainMapEquivZeroCycles) h
  exact congrArg (fun F : ComposableArrows (ChainComplex A ℤ) 1 =>
    Arrow.mk ((HomotopyCategory.quotient A _).map F.hom)) h

end Preadditive

variable [Abelian A] [IsGrothendieckAbelian.{w} A] {Q : ObjectProperty (ChainComplex A ℤ)}
  {M : (fullChainComplexDGCategory Q).NerveModel} {M' : (chainComplexDGCategory A).NerveModel}
  {j : M.toSSet ⟶ M'.toSSet} {L : M'.toSSet ⟶ M.toSSet}

/-- Let `Q` be the property of being fibrant in the injective model structure. A left adjoint `L` of
the inclusion of the fibrant complexes in all chain complexes inverts an edge if and only if its
chain map is a quasi-isomorphism. -/
theorem isIso_homMk_map_iff_quasiIso
    (hQ : ∀ X : ChainComplex A ℤ, Q X ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : X ⟶ 0))
    (hj : ∀ (n : ℕ) (s : M.toSSet _⦋n⦌),
      (M'.equiv n (j.app (op ⦋n⦌) s)).1 = ofInduced (M.equiv n s).1)
    (hj' : SimplicialMap.IsFullyFaithful j) (hL : IsQuasicategoryLeftAdjoint L j)
    {x y : M'.toSSet _⦋0⦌} (E : M'.toSSet.Edge x y) :
    IsIso (homMk (E.map L)) ↔ QuasiIso (M'.edgeEquivChainMap x y E) := by
  have := M.quasicategory
  have := M'.quasicategory
  obtain ⟨F, _, _, hobj, hmap⟩ := exists_functor_homotopyCategory M'
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  obtain ⟨ff⟩ := hj'.ordinary
  have := ff.full
  have := ff.faithful
  have hv (d : M.toSSet _⦋0⦌) : M'.vertex (j.app (op ⦋0⦌) d) = (M.vertex d).obj :=
    congrArg (fun x => x.1 0) (hj 0 d)
  let P : ObjectProperty (HomotopyCategory A (.down ℤ)) := fun K => Q K.as
  have hf : P.isLocal (F.map (homMk E)) ↔ QuasiIso (M'.edgeEquivChainMap x y E) :=
    (Iff.of_eq (congrArg (fun a : Arrow _ => P.isLocal a.hom) (hmap x y E))).trans
      (isLocal_quotient_map_iff_quasiIso.{w} hQ _)
  have h (Z : M'.toSSet.HomotopyCategory) :
      Function.Bijective (fun g : mk y ⟶ Z => homMk E ≫ g) ↔
        Function.Bijective fun g : F.obj (mk y) ⟶ F.obj Z => F.map (homMk E) ≫ g := by
    let ff := Functor.FullyFaithful.ofFullyFaithful F
    rw [← Function.Bijective.of_comp_iff' ff.homEquiv.bijective,
      ← Function.Bijective.of_comp_iff _ ff.homEquiv.bijective]
    exact Iff.of_eq (congrArg _ (funext fun g => F.map_comp _ _))
  refine (ObjectProperty.isLocal_iff_isIso_map adj (homMk E)).symm.trans (Iff.trans ?_ hf)
  constructor
  · intro hE K hK
    obtain ⟨d, hd⟩ := M.vertex_bijective.2 ⟨K.as, hK⟩
    obtain rfl : F.obj (mk (j.app (op ⦋0⦌) d)) = K := (hobj _).trans
      (congrArg (HomotopyCategory.quotient A _).obj ((hv d).trans (congrArg (·.obj) hd)))
    exact (h _).1 (hE _ ⟨mk d, rfl⟩)
  · rintro hE _ ⟨d, rfl⟩
    refine (h _).2 (hE _ ?_)
    have hd : Q (M'.vertex (j.app (op ⦋0⦌) d.as.as)) := hv d.as.as ▸ (M.vertex d.as.as).property
    exact (congrArg P (hobj _)).mpr hd

/-- Let `Q` be the property of being fibrant in the injective model structure. A left adjoint `L` of
the inclusion of the fibrant complexes in all chain complexes is the localization of the
differential graded nerve of all chain complexes at the quasi-isomorphisms. -/
theorem isLocalizationAt_quasiIso_of_leftAdjoint
    (hQ : ∀ X : ChainComplex A ℤ, Q X ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : X ⟶ 0))
    (hj : ∀ (n : ℕ) (s : M.toSSet _⦋n⦌),
      (M'.equiv n (j.app (op ⦋n⦌) s)).1 = ofInduced (M.equiv n s).1)
    (hj' : SimplicialMap.IsFullyFaithful j) (hL : IsQuasicategoryLeftAdjoint L j) :
    IsLocalizationAt (fun x y E => QuasiIso (M'.edgeEquivChainMap x y E)) L := by
  have := M.quasicategory
  have := M'.quasicategory
  have h : IsLocalizationAt (fun _ _ E => IsIso (homMk (E.map L))) L :=
    IsLocalizationFunctor.isLocalizationAt ⟨j, hL, hj'⟩
  have e : (fun ⦃x y : M'.toSSet _⦋0⦌⦄ (E : M'.toSSet.Edge x y) => IsIso (homMk (E.map L))) =
      fun x y E => QuasiIso (M'.edgeEquivChainMap x y E) := by
    funext x y E
    exact propext (isIso_homMk_map_iff_quasiIso.{w} hQ hj hj' hL E)
  exact e ▸ h

/-- Let `Q` be the property of being fibrant in the injective model structure. Let `g` be the strict
map from the nerve of the category of chain complexes to the differential graded nerve of all chain
complexes, and let `L` be a left adjoint of the inclusion of the fibrant complexes. Then `g ≫ L` is
the localization of the nerve of the category of chain complexes at the quasi-isomorphisms. -/
theorem isLocalizationAt_quasiIso_nerve_comp_leftAdjoint
    (hQ : ∀ X : ChainComplex A ℤ, Q X ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : X ⟶ 0))
    (hj : ∀ (n : ℕ) (s : M.toSSet _⦋n⦌),
      (M'.equiv n (j.app (op ⦋n⦌) s)).1 = ofInduced (M.equiv n s).1)
    (hj' : SimplicialMap.IsFullyFaithful j) (hL : IsQuasicategoryLeftAdjoint L j)
    {g : CategoryTheory.nerve (ChainComplex A ℤ) ⟶ M'.toSSet}
    (hg : ∀ (n : ℕ) (F : ComposableArrows (ChainComplex A ℤ) n),
      (M'.equiv n (g.app (op ⦋n⦌) F)).1 = ofComposableArrows chainMapEquivZeroCycles F) :
    IsLocalizationAt (fun _ _ e => QuasiIso
      (ComposableArrows.hom (C := ChainComplex A ℤ) (n := 1) e.edge)) (g ≫ L) := by
  have := M.quasicategory
  have hg' := NerveModel.isLocalizationAt_isHomotopyInverse (M := M')
    (U := chainComplexUnderlyingCategory A)
    (fun X => (exists_cylinder_chainComplex X).imp fun _ h => h.2) hg
  have hedge {x y} (e : (CategoryTheory.nerve (ChainComplex A ℤ)).Edge x y) :
      e.edge = ComposableArrows.mk₁ (M'.edgeEquivChainMap _ _ (e.map g)) :=
    ofComposableArrows_injective (D := chainComplexDGCategory A) chainMapEquivZeroCycles
      ((hg 1 e.edge).symm.trans (M'.equiv_edge_eq_ofComposableArrows (e.map g)))
  refine isLocalizationAt_comp hg' (isLocalizationAt_quasiIso_of_leftAdjoint.{w} hQ hj hj' hL)
    ?_ (fun x y e he => ?_) fun x y E hE => ?_
  · rintro x y e ⟨f, h₁, h₂⟩
    obtain ⟨h₁⟩ := (exists_d_eq_chainMapEquivZeroCycles_sub_iff _ _).1 h₁
    obtain ⟨h₂⟩ := (exists_d_eq_chainMapEquivZeroCycles_sub_iff _ _).1 h₂
    exact (HomotopyEquiv.mk _ f h₁ h₂).quasiIso_hom
  · rw [hedge e] at he
    exact he
  · let e : (CategoryTheory.nerve (ChainComplex A ℤ)) _⦋1⦌ :=
      ComposableArrows.mk₁ (M'.edgeEquivChainMap x y E)
    exact ⟨_, _, SSet.Edge.mk' e, hE, (M'.equiv 1).injective (Subtype.ext
      ((hg 1 _).trans (M'.equiv_edge_eq_ofComposableArrows E).symm))⟩

end HigherAlgebra.GrothendieckAbelian
