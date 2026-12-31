module

public import HASpec.Ch02.S02.S04.I016
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.FinitePointed.OrthogonalFactorization
import HigherAlgebra.FinitePointed.UniqueLifting
import HigherAlgebra.Nerve.CostructuredArrowCones
import HigherAlgebra.Operad.InfinityOperad
import HigherAlgebra.Operad.InertLimit
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter2.NerveInnerFibrations
import all HigherToposTheory.Chapter4.FullSubcategoryComma
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import all HigherToposTheory.Chapter5.SaturatedOrdinaryNerve
import all HigherToposTheory.Chapter7.NervePointedObjects
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import Mathlib.Logic.Equiv.Prod

/-!
# Relative limits of active arrows of finite pointed sets

[Higher Algebra, Lemma 2.2.4.16](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=216),
pp. 216–217. In the ordinary arrow category, factor each composite of the active arrow with a
projection into an inert map followed by an active map. The resulting squares give coCartesian
lifts. The pointwise formula of the proof gives the unique lift of a family of squares, including
the empty family. This supplies the mapping space condition for the nerve. The comparison of
arrow categories restricts to the active arrows and commutes with evaluation at the target.
-/

open CategoryTheory Opposite SSet HigherAlgebra
open HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory
open HigherToposTheory (evalAtVertex fullSubcategory nerveEdge nerveArrowCategoryIso
  simplicialLeftCone simplicialLeftConePoint)
open scoped Simplicial

universe u

namespace HABook.ActivePointedRelativeLimit

noncomputable section

private abbrev isActive : ObjectProperty (Arrow FinitePointed.{u}) :=
  fun a ↦ a.hom.toFun ⁻¹' {none} = {none}

private abbrev A := isActive.{u}.FullSubcategory

private abbrev target : A.{u} ⥤ FinitePointed.{u} :=
  isActive.ι ⋙ Arrow.rightFunc

-- Factorization against an active arrow as in Lurie's square on p. 216.
private theorem strong {X Y : A.{u}} (e : X ⟶ Y) (he : IsInert e.hom.left) :
    target.IsStronglyCocartesian (target.map e) e where
  universal_property' {Z} g h _ := by
    have hh : h.hom.right = e.hom.right ≫ g :=
      (IsHomLift.eq_of_isHomLift target (target.map e ≫ g) h).symm
    have sq : CommSq h.hom.left e.hom.left Z.obj.hom (Y.obj.hom ≫ g) := by
      constructor
      rw [Arrow.w, hh, ← Category.assoc, ← Category.assoc, Arrow.w]
    obtain ⟨d, ⟨hd, hd'⟩, hu⟩ := HigherToposTheory.hasUniqueLiftingProperty_iff.1
      (hasUniqueLiftingProperty_of_inert_active _ _ he Z.property) sq
    let k : Y ⟶ Z := ObjectProperty.homMk (Arrow.homMk d g hd')
    refine ⟨k, ⟨IsHomLift.map (p := target) k, ?_⟩, ?_⟩
    · exact isActive.hom_ext (Arrow.hom_ext _ _ hd hh.symm)
    rintro k' ⟨hk', hc⟩
    have r : k'.hom.right = g := (IsHomLift.eq_of_isHomLift target g k').symm
    refine isActive.hom_ext (Arrow.hom_ext _ _ (hu k'.hom.left ⟨?_, ?_⟩) r)
    · exact congrArg (fun l : X ⟶ Z ↦ l.hom.left) hc
    · rw [Arrow.w, r]

private theorem inert_lifts : Operad.HasInertLifts (nerveMap.{u, u} target.{u}) := by
  intro M N f _ x hx
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  obtain rfl := nerveMap_app_mk₀_eq_iff.1 hx
  obtain ⟨K, γ, b, hγ, hb, h⟩ := inert_active_factorization_system.1 _ _ (X.obj.hom ≫ f)
  let Y : A.{u} := ⟨Arrow.mk b, hb⟩
  let e : X ⟶ Y := ObjectProperty.homMk (Arrow.homMk γ f h)
  have : target.IsStronglyCocartesian f e := strong e hγ
  exact ⟨_, CategoryTheory.nerve.edgeMk e, isCocartesianLift_nerveMap e f⟩

-- The pointwise formula of p. 217, applied also when the family is empty.
private theorem glue {M N A : FinitePointed.{u}}
    (β : M ⟶ N) (hβ : β.toFun ⁻¹' {none} = {none})
    (K : ULift.{u} (Fin N.arity) → FinitePointed.{u})
    (γ : ∀ i, M ⟶ K i) (b : ∀ i, K i ⟶ FinitePointed.obj 1)
    (hγ : ∀ i, IsInert (γ i)) (hb : ∀ i, (b i).toFun ⁻¹' {none} = {none})
    (h : ∀ i, γ i ≫ b i = β ≫ ρ N i)
    (t : A ⟶ N) (ε : ∀ i, A ⟶ K i) (hε : ∀ i, ε i ≫ b i = t ≫ ρ N i) :
    ∃! f : A ⟶ M, f ≫ β = t ∧ ∀ i, f ≫ γ i = ε i := by
  -- An active map reflects the basepoint. Thus the i-th component is supported on
  -- the fiber over i, both for the given projections and for the proposed cone.
  have reflects (f : M ⟶ N) (hf : f.toFun ⁻¹' {none} = {none}) {y}
      (hy : f.toFun y = none) : y = none := by
    have : y ∈ f.toFun ⁻¹' {none} := hy
    rwa [hf] at this
  have support {X : FinitePointed.{u}} (d : X ⟶ N) (i : ULift.{u} (Fin N.arity))
      (v : X ⟶ K i) (hv : v ≫ b i = d ≫ ρ N i) (x : Option (ULift.{u} (Fin X.arity))) :
      v.toFun x = none ↔ d.toFun x ≠ some i := by
    have h₀ : v.toFun x = none ↔ (v ≫ b i).toFun x = none := by
      change v.toFun x ∈ ({none} : Set _) ↔ v.toFun x ∈ (b i).toFun ⁻¹' {none}
      rw [hb]
    rw [h₀, hv]
    change (ρ N i).toFun (d.toFun x) = none ↔ _
    simp [ρ_toFun]
  have point (x : Option (ULift.{u} (Fin A.arity))) :
      ∃! y, β.toFun y = t.toFun x ∧ ∀ i, (γ i).toFun y = (ε i).toFun x := by
    cases hx : t.toFun x with
    | none =>
      refine ⟨none, ⟨β.map_point, fun i ↦ ?_⟩, fun y hy ↦ reflects β hβ hy.1⟩
      exact (γ i).map_point.trans ((support t i _ (hε i) x).2 (by simp [hx])).symm
    | some i =>
      have hn : (ε i).toFun x ≠ none := fun e ↦ (support t i _ (hε i) x).1 e hx
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hn
      obtain ⟨y, hy, unique⟩ := hγ i j
      have hβy : β.toFun y = some i := by
        by_contra hne
        exact Option.some_ne_none j (hy.symm.trans ((support β i _ (h i) y).2 hne))
      refine ⟨y, ⟨hβy, fun k ↦ ?_⟩, fun z hz ↦ unique z ((hz.2 i).trans hj)⟩
      by_cases hik : i = k
      · subst k
        exact hy.trans hj.symm
      · exact ((support β k _ (h k) y).2 (by simp [hβy, hik])).trans
          ((support t k _ (hε k) x).2 (by simp [hx, hik])).symm
  choose f hf using fun x ↦ (point x).exists
  refine ⟨⟨f, reflects β hβ ((hf none).1.trans t.map_point)⟩,
    ⟨Pointed.Hom.ext (funext fun x ↦ (hf x).1),
      fun i ↦ Pointed.Hom.ext (funext fun x ↦ (hf x).2 i)⟩, ?_⟩
  rintro g ⟨hg, hg'⟩
  apply Pointed.Hom.ext
  funext x
  exact (point x).unique
    ⟨congrArg (fun k : A ⟶ N ↦ k.toFun x) hg,
      fun i ↦ congrArg (fun k : A ⟶ K i ↦ k.toFun x) (hg' i)⟩ (hf x)

-- A product calculation for one chosen family of lifts suffices for every family.
private theorem segal : Operad.HasSegalMappingSpaces (nerveMap.{u, u} target.{u}) := by
  intro M N δ z x hz hx y e he
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨Z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain rfl := nerveMap_app_mk₀_eq_iff.1 hx
  obtain rfl := nerveMap_app_mk₀_eq_iff.1 hz
  let J := ULift.{u} (Fin X.obj.right.arity)
  choose K γ b hγ hb h using fun i : J ↦
    inert_active_factorization_system.1 _ _ (X.obj.hom ≫ ρ X.obj.right i)
  let Y (i : J) : A.{u} := ⟨Arrow.mk (b i), hb i⟩
  let l (i : J) : X ⟶ Y i := ObjectProperty.homMk (Arrow.homMk (γ i) (ρ X.obj.right i) (h i))
  have hl (i : J) : target.IsStronglyCocartesian (ρ X.obj.right i) (l i) := strong (l i) (hγ i)
  refine IsMappingSpaceProduct.of_isCocartesianLift (isMappingSpaceProduct_nerveMap
    (F := target) (r := ρ X.obj.right) (f := δ) (a := Z) l ?_)
    (fun i ↦ isCocartesianLift_nerveMap (l i) (ρ X.obj.right i)) he
  intro g hg
  have hr (i : J) : (g i).hom.right = δ ≫ ρ X.obj.right i :=
    (IsHomLift.eq_of_isHomLift target _ (g i)).symm
  obtain ⟨d, ⟨hd, hd'⟩, hu⟩ := glue X.obj.hom X.property K γ b hγ hb h
    (Z.obj.hom ≫ δ) (fun i ↦ (g i).hom.left) (fun i ↦ by
      rw [Category.assoc, ← hr]
      exact Arrow.w (g i).hom)
  let k : Z ⟶ X := ObjectProperty.homMk (Arrow.homMk d δ hd)
  refine ⟨k, ⟨IsHomLift.map (p := target) k, fun i ↦ ?_⟩, ?_⟩
  · exact isActive.hom_ext (Arrow.hom_ext _ _ (hd' i) (hr i).symm)
  rintro k' ⟨hk', hc⟩
  have r : k'.hom.right = δ := (IsHomLift.eq_of_isHomLift target δ k').symm
  refine isActive.hom_ext (Arrow.hom_ext _ _ (hu k'.hom.left ⟨?_, ?_⟩) r)
  · rw [Arrow.w, r]
  · exact fun i ↦ congrArg (fun l : Z ⟶ Y i ↦ l.hom.left) (hc i)

private abbrev B := FinitePointed.nerve.{u}

private def P : ObjectProperty ((CategoryTheory.ihom
    (Δ[1] : SSet.{u})).obj B).HomotopyCategory := fun a ↦
  ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
    (functionSpaceVertexEquiv _ _).symm (HomotopyCategory.objEquiv a) = nerveEdge f ∧
      f.toFun ⁻¹' {none} = {none}

private abbrev act := fullSubcategory _ P.{u}

private abbrev p : (act.{u} : SSet.{u}) ⟶ B :=
  act.ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) B

private abbrev arrowIso := nerveArrowCategoryIso FinitePointed.{u}

private theorem objects :
    Nerve.objectsOf (P.{u}.inverseImage (SSet.mapHomotopyCategory arrowIso.hom)) = isActive := by
  funext a
  obtain ⟨M, N, f⟩ := a
  change (∃ (M' N' : FinitePointed.{u}) (g : M' ⟶ N'),
      (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) B).symm
        ((HigherToposTheory.ordinaryArrowNerveComparison FinitePointed.{u}).app (op ⦋0⦌)
          (HigherToposTheory.nerveVertex (Arrow.mk f))) = nerveEdge g ∧
        g.toFun ⁻¹' {none} = {none}) = (f.toFun ⁻¹' {none} = {none})
  rw [HigherToposTheory.ordinaryArrowNerveComparison_vertex,
    ← HigherToposTheory.functionSpaceVertexEquiv_eq_arrowVertex, Equiv.symm_apply_apply]
  apply propext
  refine ⟨?_, fun h ↦ ⟨M, N, f, rfl, h⟩⟩
  rintro ⟨M', N', g, hg, ha⟩
  have he : Arrow.mk f = Arrow.mk g := ComposableArrows.arrowEquiv.symm.injective
    (SSet.yonedaEquiv.symm.injective hg)
  exact (show isActive (Arrow.mk f) from he.symm ▸ (show isActive (Arrow.mk g) from ha))

-- Restriction of the ordinary arrow comparison to the two full subcategories.
private theorem restricted (Q : ObjectProperty (CategoryTheory.nerve
    (Arrow FinitePointed.{u})).HomotopyCategory)
    (hQ : fullSubcategory _ Q = act.preimage arrowIso.hom) :
    ∃ e : CategoryTheory.nerve (Nerve.objectsOf Q).FullSubcategory ≅ (act : SSet.{u}),
      e.hom ≫ p = nerveMap.{u, u} ((Nerve.objectsOf Q).ι ⋙ Arrow.rightFunc) := by
  have : IsIso (act.fromPreimage arrowIso.hom) :=
    (act.isPullback_fromPreimage arrowIso.hom).isIso_fst_of_isIso
  let e := asIso (Nerve.nerveToFullSubcategory Q) ≪≫ Subcomplex.eqToIso hQ ≪≫
    asIso (act.fromPreimage arrowIso.hom)
  refine ⟨e, ?_⟩
  have ht : arrowIso.{u}.hom ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) B =
      nerveMap Arrow.rightFunc := HigherToposTheory.nerveArrowCategoryIso_hom_target _
  rw [show e.hom = _ from Iso.trans_hom _ _, Iso.trans_hom, asIso_hom, asIso_hom, p,
    Category.assoc, Category.assoc, ← Category.assoc (act.fromPreimage _),
    Subcomplex.fromPreimage_ι, Category.assoc, ht, ← Category.assoc (Subcomplex.eqToIso _).hom,
    Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι, ← Category.assoc,
    Nerve.nerveToFullSubcategory_ι]
  rfl

private theorem comparison : ∃ e : CategoryTheory.nerve A.{u} ≅ (act : SSet.{u}),
    e.hom ≫ p = nerveMap.{u, u} target := by
  have h := restricted _ (HigherToposTheory.PointwiseKanExtension.fullSubcategory_preimage_eq
    P.{u} arrowIso.hom).symm
  rw [objects] at h
  exact h

end
end HABook.ActivePointedRelativeLimit

open HABook.ActivePointedRelativeLimit in
/-- Higher Algebra, Lemma 2.2.4.16. CoCartesian lifts of the inert projections in the active
arrow category determine a unique cone. The cone is a limit relative to evaluation at the target. -/
public theorem HABook.activePointedRelativeLimit : HASpec.activePointedRelativeLimit.{u} := by
  intro N x f hx hf
  refine ⟨existsUnique_discreteCone x f (fun i ↦ (hf i).1), fun c hc ↦ ?_⟩
  change (act.{u} : SSet.{u}) _⦋0⦌ at x
  change ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ (act : SSet.{u})) at f
  change simplicialLeftCone (CategoryTheory.nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶
    (act : SSet.{u}) at c
  change simplicialLeftConePoint.app _ ≫ c = SSet.const x ∧ ∀ i, discreteConeLeg i ≫ c = f i at hc
  obtain ⟨e, he⟩ := comparison.{u}
  let q := nerveMap.{u, u} target.{u}
  have hi : e.inv ≫ q = p := (Iso.inv_comp_eq e).2 he.symm
  have sq : IsPullback e.inv p q (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨hi.trans (Category.comp_id _).symm⟩
  have sq' : IsPullback e.hom q p (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2
    inferInstance
  apply isRelativeLimitDiagram_of_isPullback sq
  have x' : q.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) x) = ComposableArrows.mk₀ N :=
    (ConcreteCategory.congr_hom (congr_app hi _) x).trans hx
  have hleg (i) : discreteConeLeg i ≫ c ≫ e.inv = f i ≫ e.inv := by
    rw [← Category.assoc, hc.2 i]
  have hg (i) : (discreteConeLeg i ≫ c ≫ e.inv) ≫ q = nerveEdge (ρ N i) := by
    rw [hleg, Category.assoc, hi]
    exact (hf i).2.1
  refine Operad.isRelativeLimitDiagram_of_isInertEdge (g := ρ N) inert_lifts segal
    (Equiv.sigmaUnique _ (fun _ ↦ ULift.{u} (Fin 1))) ?_ x' ?_ ?_ hg
  · exact fun s ↦ (comp_ρ_toFun_eq_some_iff (𝟙 N) s.1 s.2 _).2 rfl
  · rw [← Category.assoc, hc.1, SSet.const_comp]
  · intro i
    refine ⟨⟨_, _, _, hg i, isInert_ρ N i⟩, ?_⟩
    apply HigherToposTheory.isCocartesianEdge_of_isPullback sq'
    rw [hleg, Category.assoc, e.inv_hom_id, Category.comp_id]
    exact (hf i).2.2
