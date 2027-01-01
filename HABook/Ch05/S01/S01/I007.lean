module

public import HASpec.Ch05.S01.S01.I007
import all HABook.Ch05.S01.S01.I004
import all HABook.Ch05.S01.S02.I001
import HigherAlgebra.Operad.TruncatedTargetRestriction
import HigherAlgebra.Operad.AlgebraCategory
import all HigherAlgebra.Quasicategory.MapsOverSubcategory
import HigherAlgebra.SimplicialCategory.NerveMappingSpaces
import HigherToposTheory.Chapter1.TopologicalNerveQuasicategory
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting
import all LeanFormalizations.Quasicategories.SectionSpaceRestriction

import all HigherToposTheory.Chapter1.RelativeCubicalLifting
import HigherToposTheory.Chapter1.RealizedBooleanCube
import HigherToposTheory.Chapter1.TopologicalNerve
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import all HigherToposTheory.Chapter5.CoherentNerveBoundaryFillers
import HigherAlgebra.SimplicialCategory.TopologicalNerve

/-!
# Little-cubes algebras in truncated targets

For HA 5.1.1.7, the connectivity of the little-cubes projection supplies its
low-dimensional boundary lifts. Restriction is an equivalence on sections over
finite pointed sets, and the canonical coCartesian lifts of inert maps detect
which sections are algebras.
-/

open CategoryTheory HigherAlgebra HigherToposTheory Limits SSet
open scoped Simplicial Topology unitInterval

universe u

namespace HABook

private theorem lift_cube_of_discrete {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] {d : ℕ} (f : C(X, Y))
    (hs : Function.Surjective (zerothHomotopyMap f))
    (h₀ : 0 < d → Function.Injective (zerothHomotopyMap f))
    (hπ : ∀ (j : ℕ), j + 1 < d → ∀ x, Function.Injective (homotopyGroupMap f x j))
    (a : C(↥(Cube.boundary (Fin d)), X)) (b : C(Fin d → I, Y))
    (w : ∀ z : Cube.boundary (Fin d), b z = f (a z)) :
    ∃ c : C(Fin d → I, X), (∀ z : Cube.boundary (Fin d), c z = a z) ∧ f.comp c = b := by
  cases d with
  | zero =>
    let z : Fin 0 → I := Fin.elim0
    obtain ⟨⟨x⟩, hx⟩ := hs (.mk (b z))
    have hPath : Joined (f x) (b z) := Quotient.exact hx
    obtain ⟨p⟩ := hPath
    have hxy : f x = b z :=
      p.source.symm.trans ((p.continuous.isConst_of_preconnectedSpace (0 : I) 1).trans p.target)
    refine ⟨ContinuousMap.const _ x, ?_, ContinuousMap.ext fun w ↦ ?_⟩
    · rintro ⟨_, i, _⟩
      exact i.elim0
    · exact hxy.trans (congrArg b (Subsingleton.elim z w))
  | succ d =>
    obtain ⟨A, x, hf, hx⟩ := RelativeCube.normalize a
    obtain ⟨c, hc, ⟨H⟩⟩ := RelativeCube.deform a b w A hf (fun b' hb' ↦ by
      refine RelativeCube.normalized x (A.curry 1) b' hb' hx ?_ ?_
      · intro v hv h
        let V : GenLoop (Fin d) X x := ⟨v, hv⟩
        suffices (⟦V⟧ : π_ d X x) = ⟦GenLoop.const⟧ from Quotient.exact this
        have e : (⟦postcomposeGenLoop f V⟧ : π_ d Y (f x)) = ⟦GenLoop.const⟧ := Quotient.sound h
        cases d with
        | zero =>
          apply HomotopyGroup.pi0EquivZerothHomotopy.injective
          apply h₀ (by omega)
          exact congrArg HomotopyGroup.pi0EquivZerothHomotopy e
        | succ j => exact hπ j (by omega) x e
      · intro b'' hb''
        let z : Cube.boundary (Fin (d + 1)) := ⟨fun _ ↦ 0, ⟨0, Or.inl rfl⟩⟩
        have he : f.comp (ContinuousMap.const _ x) = b'' := ContinuousMap.ext fun w ↦
          (hb'' z z.property).symm.trans (b''.continuous.isConst_of_preconnectedSpace z w)
        exact ⟨ContinuousMap.const _ x, fun _ _ ↦ rfl, he.symm ▸ ContinuousMap.HomotopicRel.refl _⟩)
    refine ⟨c, hc, ContinuousMap.ext fun z ↦ ?_⟩
    exact (H.apply_zero z).symm.trans
      (((H.toHomotopy.evalAt z).continuous.isConst_of_preconnectedSpace (0 : I) 1).trans
        (H.apply_one z))

private theorem hasLiftingProperty_cgSingular_cubeBoundary
    {X Y : CompactlyGeneratedWeakHausdorff.{u}} (f : X ⟶ Y)
    [DiscreteTopology Y.obj] (d : ℕ)
    (hs : Function.Surjective (zerothHomotopyMap (cgForgetToTop.map f).hom))
    (h₀ : 0 < d → Function.Injective (zerothHomotopyMap (cgForgetToTop.map f).hom))
    (hπ : ∀ (j : ℕ), j + 1 < d → ∀ x, Function.Injective (homotopyGroupMap (cgForgetToTop.map f).hom x j)) :
    HasLiftingProperty (simplicialCubeBoundary d).ι (cgSingular.map f) := by
  let T := cgForgetToTop.map f
  have ht : HasLiftingProperty (toTop.map (simplicialCubeBoundary d).ι) T := by
    constructor
    intro a b sq
    let e := RealizedBooleanCube.boundaryHomeo.{u} d
    let E := RealizedBooleanCube.homeo.{u} d
    let a' := a.hom.comp ⟨e.symm, e.symm.continuous⟩
    let b' := b.hom.comp ⟨E.symm, E.symm.continuous⟩
    have w (z : Cube.boundary (Fin d)) : b' z = T.hom (a' z) := by
      change b (E.symm z.val) = T (a (e.symm z))
      have hz : toTop.map (simplicialCubeBoundary d).ι (e.symm z) = E.symm z.val := by
        apply E.injective
        rw [E.apply_symm_apply, ← RealizedBooleanCube.boundaryHomeo_apply, e.apply_symm_apply]
      exact (congrArg b hz).symm.trans
        (congrArg (fun hh : toTop.obj (simplicialCubeBoundary d : SSet.{u}) ⟶ _ ↦ hh (e.symm z))
          sq.w).symm
    let : DiscreteTopology (cgForgetToTop.obj Y) := ‹DiscreteTopology Y.obj›
    obtain ⟨c, hc, hct⟩ := lift_cube_of_discrete T.hom hs h₀ hπ a' b' w
    refine ⟨⟨TopCat.ofHom (c.comp E), ?_, ?_⟩⟩
    · ext z
      change c (E (toTop.map (simplicialCubeBoundary d).ι z)) = a z
      rw [← RealizedBooleanCube.boundaryHomeo_apply]
      exact (hc (e z)).trans (congrArg a (e.symm_apply_apply z))
    · ext z
      exact (congrArg (fun (h : C(Fin d → I, Y.obj)) ↦ h (E z)) hct).trans
        (congrArg b (E.symm_apply_apply z))
  let := (sSetTopAdj.hasLiftingProperty_iff _ _).1 ht
  exact HasLiftingProperty.of_arrow_iso_right _ (Arrow.isoMk
    (cgSingularIso.app X).symm (cgSingularIso.app Y).symm ((cgSingularIso.inv.naturality f).symm))

open EnrichedCategory Opposite
open HigherToposTheory.CoherentNerveBoundaryFillers RealizedCoherentBoundary

private theorem mapHom_transport {A B : SmallSimplicialCategory.{u}}
    (F : A ⟶ B) {x y x' y' : A} (hx : x = x') (hy : y = y') :
    eqToHom (congrArg₂ (fun a b : A ↦ a ⟶[SSet.{u}] b) hx hy) ≫ F.map x' y' =
      F.map x y ≫ eqToHom (congrArg₂ (fun a b : B ↦ a ⟶[SSet.{u}] b)
        (congrArg F.obj hx) (congrArg F.obj hy)) := by
  subst x' y'
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem endpointFiller_naturality {C D : SmallSimplicialCategory.{u}}
    (F : C ⟶ D) {d : ℕ} {f : (∂Δ[d + 1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj C}
    (g : NerveFillers f) :
    let j := simplicialNerveFunctor.map F
    let h := coherentRealizationAdjunction.homEquiv_naturality_right_symm f F
    let x := boundaryVertex.{u} d 0
    let y := boundaryVertex.{u} d (Fin.last (d + 1))
    (endpointFiller f g).val ≫ F.map ((boundaryAdjunct f).obj x) ((boundaryAdjunct f).obj y) =
      (endpointFiller (f ≫ j) ⟨g.val ≫ j, by rw [← Category.assoc, g.prop]⟩).val ≫
        eqToHom (congrArg (fun P : coherentRealization.obj (∂Δ[d + 1] : SSet.{u}) ⟶ D ↦
          P.obj x ⟶[SSet.{u}] P.obj y) h) := by
  dsimp only
  rw [endpointFiller_val, endpointFiller_val]
  let x := boundaryVertex.{u} d 0
  let y := boundaryVertex.{u} d (Fin.last (d + 1))
  let J := coherentRealizationAdjunction
  let G := (J.homEquiv _ _).symm g.val
  let a := boundaryAdjunct f
  let a' := boundaryAdjunct (f ≫ simplicialNerveFunctor.map F)
  let P : a' = a ≫ F := J.homEquiv_naturality_right_symm f F
  have ha : inclusion d ≫ G = a := adjunct_restrict f g
  let HA (U : coherentRealization.obj (∂Δ[d + 1] : SSet.{u}) ⟶ C) : SSet.{u} :=
    U.obj x ⟶[SSet.{u}] U.obj y
  let HB (U : coherentRealization.obj (∂Δ[d + 1] : SSet.{u}) ⟶ D) : SSet.{u} :=
    U.obj x ⟶[SSet.{u}] U.obj y
  have key (G' : coherentRealization.obj (Δ[d + 1] : SSet.{u}) ⟶ D)
      (hG' : G' = G ≫ F) (hr : inclusion d ≫ G' = a') :
      (G.map ((inclusion d).obj x) ((inclusion d).obj y) ≫ eqToHom (congrArg HA ha)) ≫
          F.map (a.obj x) (a.obj y) =
        (G'.map ((inclusion d).obj x) ((inclusion d).obj y) ≫ eqToHom (congrArg HB hr)) ≫
          eqToHom (congrArg HB P) := by
    subst G'
    have hx : (inclusion d ≫ G).obj x = a.obj x := congrArg (fun K ↦ K.obj x) ha
    have hy : (inclusion d ≫ G).obj y = a.obj y := congrArg (fun K ↦ K.obj y) ha
    change (G.map ((inclusion d).obj x) ((inclusion d).obj y) ≫
      eqToHom (congrArg HA ha)) ≫ F.map (a.obj x) (a.obj y) =
      ((G.map ((inclusion d).obj x) ((inclusion d).obj y) ≫
        F.map ((inclusion d ≫ G).obj x) ((inclusion d ≫ G).obj y)) ≫
        eqToHom (congrArg HB hr)) ≫ eqToHom (congrArg HB P)
    simp only [Category.assoc, eqToHom_trans]
    exact congrArg (G.map ((inclusion d).obj x) ((inclusion d).obj y) ≫ ·)
      (mapHom_transport F hx hy)
  simp only [Category.assoc]
  congr 1
  simpa only [Category.assoc] using key _ (J.homEquiv_naturality_right_symm g.val F) (adjunct_restrict
    (f ≫ simplicialNerveFunctor.map F) ⟨g.val ≫ simplicialNerveFunctor.map F,
      by rw [← Category.assoc, g.prop]⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem hasLiftingProperty_nerve_positive {C D : SmallSimplicialCategory.{u}}
    (F : C ⟶ D) (d : ℕ)
    (h : ∀ x y : C, HasLiftingProperty (simplicialCubeBoundary d).ι (F.map x y)) :
    HasLiftingProperty (boundary (d + 1)).ι (simplicialNerveFunctor.map F) := by
  constructor
  intro f g s
  let j := simplicialNerveFunctor.map F
  let a := boundaryAdjunct f
  let x := boundaryVertex.{u} d 0
  let y := boundaryVertex.{u} d (Fin.last (d + 1))
  let bottom : NerveFillers (f ≫ j) := ⟨g, s.w.symm⟩
  let P := (coherentRealizationAdjunction.homEquiv_naturality_right_symm f F)
  let e := eqToHom (congrArg (fun L : coherentRealization.obj (∂Δ[d + 1] : SSet.{u}) ⟶ D ↦
    L.obj x ⟶[SSet.{u}] L.obj y) P)
  have square : CommSq (endpointBoundaryMap f) (simplicialCubeBoundary d).ι (F.map (a.obj x) (a.obj y))
      ((endpointFiller (f ≫ j) bottom).val ≫ e) := ⟨by
    rw [← Category.assoc, (endpointFiller (f ≫ j) bottom).prop]
    have key (T : coherentRealization.obj (∂Δ[d + 1] : SSet.{u}) ⟶ D)
        (hT : T = a ≫ F) :
        T.map x y ≫ eqToHom (congrArg (fun U : coherentRealization.obj (∂Δ[d + 1] : SSet.{u}) ⟶ D ↦
          U.obj x ⟶[SSet.{u}] U.obj y) hT) =
          a.map x y ≫ F.map (a.obj x) (a.obj y) := by
      subst T
      rw [eqToHom_refl, Category.comp_id]
      rfl
    simp only [endpointBoundaryMap, Category.assoc]
    exact congrArg ((boundaryHomIso d).inv ≫ ·) (key _ P).symm⟩
  let := h (a.obj x) (a.obj y)
  let top : NerveFillers f := (fillerEquiv f).symm ⟨square.lift, square.fac_left⟩
  refine ⟨⟨top.val, top.prop, ?_⟩⟩
  have ht : endpointFiller f top = ⟨square.lift, square.fac_left⟩ :=
    (fillerEquiv_apply f top).symm.trans ((fillerEquiv f).apply_symm_apply _)
  have he := endpointFiller_naturality F top
  change (endpointFiller f top).val ≫ F.map (a.obj x) (a.obj y) =
    (endpointFiller (f ≫ j) _).val ≫ e at he
  rw [ht, square.fac_right] at he
  have hi : IsIso e := by dsimp [e]; infer_instance
  exact congrArg Subtype.val ((fillerEquiv (f ≫ j)).injective
    (Subtype.ext ((cancel_mono e).1 he.symm)))

open HASpec.LittleCubesBifunctorSpec

private theorem hasLiftingProperty_nerve_zero {C D : SmallSimplicialCategory.{u}}
    (F : C ⟶ D) (hF : Function.Surjective F.obj) :
    HasLiftingProperty (boundary 0).ι (simplicialNerveFunctor.map F) := by
  constructor
  intro f g sq
  obtain ⟨x, hx⟩ := hF (coherentNerveVertexEquiv D (SSet.yonedaEquiv g))
  let l := SSet.yonedaEquiv.symm ((coherentNerveVertexEquiv C).symm x)
  refine ⟨⟨l, boundary.hom_ext₀, ?_⟩⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  apply (coherentNerveVertexEquiv D).injective
  rw [coherentNerveVertexEquiv_naturality]
  simpa only [l, Equiv.apply_symm_apply] using hx

/-- The little-cubes projection has the strict boundary lifts needed to
identify its homotopy n-category with the nerve of finite pointed sets. -/
private theorem littleCubes_boundary_lifts {n k : ℕ} (hn : 0 < n) (hk : n < k)
    (m : ℕ) (hm : m ≤ n + 1) :
    HasLiftingProperty (boundary m).ι (proj.{u} k) := by
  let F := cgSingularEnrichmentFunctor.{u}.map (tForget k)
  have hv : HasLiftingProperty (boundary m).ι (topologicalNerveMap (tForget.{u} k)) := by
    change HasLiftingProperty (boundary m).ι (simplicialNerveFunctor.map F)
    cases m with
    | zero =>
      exact hasLiftingProperty_nerve_zero F (fun x ↦ ⟨x, rfl⟩)
    | succ d =>
      refine hasLiftingProperty_nerve_positive F d ?_
      intro x y
      change FinitePointed.{u} at x y
      obtain ⟨a⟩ := x
      obtain ⟨b⟩ := y
      let P := (tForget.{u} k).map (FinitePointed.obj a) (FinitePointed.obj b)
      change HasLiftingProperty (simplicialCubeBoundary d).ι (cgSingular.map P)
      have h := HABook.littleCubesMapConnective.{u} k a b
      change HABook.mapConnective ((k : ℤ) - 1) (cgForgetToTop.map P).hom at h
      have hpos : ¬ ((k : ℤ) - 1 < 0) := by omega
      have hne : (k : ℤ) - 1 ≠ 0 := by omega
      simp only [HABook.mapConnective, hpos, hne, ite_false] at h
      have hd : DiscreteTopology (TopologicalCategory.discreteSpace
        (FinitePointed.obj.{u} a ⟶ FinitePointed.obj b)).obj := inferInstance
      let : DiscreteTopology (((tForget.{u} k).obj (FinitePointed.obj a)
        ⟶[CompactlyGeneratedWeakHausdorff.{u}] (tForget.{u} k).obj (FinitePointed.obj b))).obj := hd
      exact hasLiftingProperty_cgSingular_cubeBoundary P d h.1.surjective
        (fun _ ↦ h.1.injective) (fun j hj x ↦ (h.2.1 x j (by omega)).injective)
  let := hv
  let e : Arrow.mk (topologicalNerveMap (tForget.{u} k)) ≅ Arrow.mk (proj.{u} k) :=
    Arrow.isoMk (Iso.refl _) (discreteTopologicalNerveIso FinitePointed.{u}).symm (Category.id_comp _)
  exact HasLiftingProperty.of_arrow_iso_right _ e

open HigherAlgebra.Operad HigherAlgebra.Quasicategory MonoidalClosed
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint functionSpaceDiagramPoint_pre)

private noncomputable def restrictSections {A X S : SSet.{u}} (p : A ⟶ S) (q : X ⟶ S) :
    overMappingSpace (Over.mk (𝟙 S)) (Over.mk q) ⟶ overMappingSpace (Over.mk p) (Over.mk q) :=
  pullback.lift (pullback.fst _ _ ≫ (pre p).app X) (pullback.snd _ _) (by
    change pullback.fst ((ihom S).map q) (functionSpaceDiagramPoint (𝟙 S)) ≫
        (pre p).app X ≫ (ihom A).map q =
      pullback.snd _ _ ≫ functionSpaceDiagramPoint p
    rw [← (pre p).naturality q, ← Category.assoc, pullback.condition,
      Category.assoc, functionSpaceDiagramPoint_pre, Category.comp_id])

private theorem restrictSections_categoricalEquivalences {A X S : SSet.{u}}
    [X.Quasicategory] [S.Quasicategory] (p : A ⟶ S) (q : X ⟶ S)
    (hq : IsCocartesianFibration q)
    (hX : categoricalEquivalences ((pre p).app X))
    (hS : categoricalEquivalences ((pre p).app S)) :
    categoricalEquivalences (restrictSections p q) := by
  have hf := categoricalFibrations_le_quasicategoryIsofibrations q
    hq.categoricalFibrations_of_arbitrary_base
  have hi (K : SSet.{u}) : quasicategoryIsofibrations ((ihom K).map q) :=
    LeanFormalizations.Quasicategories.quasicategoryIsofibrations_leibnizCotensor hf
      (Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom (initial.to K) q
        initialIsInitial)
  refine categoricalEquivalences_of_pullbackMap
    (overMappingSpace_isPullback (Over.mk (𝟙 S)) (Over.mk q)).flip
    (overMappingSpace_isPullback (Over.mk p) (Over.mk q)).flip
    (hi S) (hi A) ?_ ((pre p).naturality q)
    (categoricalEquivalences.id_mem Δ[0]) hS hX ?_ ?_
  · change functionSpaceDiagramPoint (𝟙 S) ≫ (pre p).app S =
      𝟙 (Δ[0] : SSet.{u}) ≫ functionSpaceDiagramPoint p
    rw [functionSpaceDiagramPoint_pre, Category.comp_id, Category.id_comp]
  · exact pullback.lift_snd _ _ _
  · exact pullback.lift_fst _ _ _

/-- The finite-pointed nerve is an `n`-category, and its mapping spaces and those of the total
category are `(n - 1)`-truncated. -/
private theorem truncated_mappingSpaces {X : SSet.{u}} [X.Quasicategory]
    (q : X ⟶ FinitePointed.nerve.{u}) (hq : IsCocartesianFibration q) (ho : IsInfinityOperad q)
    {n : ℕ} (hn : 0 < n)
    (h : ∀ x y : (nerveFiber q (FinitePointed.obj 1)) _⦋0⦌,
      IsHomotopyTruncated ((n : ℤ) - 1) (LeanFormalizations.Quasicategories.rightMappingSpace x y)) :
    IsNCategory (n : ℤ) FinitePointed.nerve.{u} ∧
      (∀ x y : X _⦋0⦌, IsHomotopyTruncated ((n : ℤ) - 1) (rightMappingSpace x y)) ∧
      ∀ x y : FinitePointed.nerve.{u} _⦋0⦌,
        IsHomotopyTruncated ((n : ℤ) - 1) (rightMappingSpace x y) := by
  let S := FinitePointed.nerve.{u}
  have hN : IsNCategory (n : ℤ) S := (isNCategory_one_nerve FinitePointed.{u}).of_le (by omega)
  have hNMaps : ∀ x y : S _⦋0⦌, IsHomotopyTruncated ((n : ℤ) - 1) (rightMappingSpace x y) :=
    ((tfae_categoricalEquivalence_isNCategory (C := S) (n := (n : ℤ)) (by omega)).out 2 3).1
      (show ∃ (D : SSet.{u}) (f : D ⟶ S), IsNCategory (n : ℤ) D ∧
          SimplicialMap.IsCategoricalEquivalence f from
        ⟨S, 𝟙 S, hN, .of_categoricalEquivalences _ (categoricalEquivalences.id_mem _)⟩)
  have hXMaps (x y : X _⦋0⦌) :
      IsHomotopyTruncated ((n : ℤ) - 1) (rightMappingSpace x y) :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso x y).hom) _).2
      (isHomotopyTruncated_mappingSpace_of_unary q hq ho hn h x y)
  exact ⟨hN, hXMaps, hNMaps⟩

open HigherAlgebra.CoherentNerve HigherAlgebra.SimplicialCategory
open HABook.LittleCubesBifunctorAux (idInertRect isDegreewiseCocartesian_idInertRect)

private theorem littleCubes_inert_lift (k : ℕ) (e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
    (he : IsInertEdge (𝟙 _) e) :
    ∃ d : (Δ[1] : SSet.{u}) ⟶ E.{u} k, IsInertEdge (proj k) d ∧ d ≫ proj k = e := by
  obtain ⟨⟨M, N, f, hf, hI⟩, -⟩ := he
  rw [Category.comp_id] at hf
  let SC := cgSingularEnrichmentFunctor.{u}.obj (tE.{u} k)
  have hKan (x y : SC) : (x ⟶[SSet.{u}] y).KanComplex :=
    singularEnrichmentHom_kanComplex (tE k) x y
  let : (simplicialNerveFunctor.obj SC).Quasicategory := topologicalNerve_quasicategory (tE k)
  obtain ⟨x, hx⟩ := (coherentNerveVertexEquiv SC).surjective (show SC from M)
  obtain ⟨y, hy⟩ := (coherentNerveVertexEquiv SC).surjective (show SC from N)
  change (show FinitePointed from coherentNerveVertexEquiv SC x) = M at hx
  change (show FinitePointed from coherentNerveVertexEquiv SC y) = N at hy
  subst M N
  let P := singularToDiscrete (tForget.{u} k)
  let z : (coherentNerveVertexEquiv SC x ⟶[SSet.{u}] coherentNerveVertexEquiv SC y) _⦋0⦌ :=
    singMk (ContinuousMap.const _ (idInertRect k f hI))
  obtain ⟨d, hd⟩ := exists_coherentNerveEdgeEquiv_eq (C := SC) (x := x) (y := y) z
  have hBase : baseMap P z = f := by
    rw [← singularToDiscrete_baseMap_apply _ z (simplexBasepoint ⦋0⦌)]
    dsimp only [z]
    rw [singEval_singMk]
    rfl
  have hdc : IsCocartesianLift (toNerve P) d f :=
    isCocartesianLift_toNerve hKan d (by rw [show edgeMap d = z from hd, hBase]; rfl)
      (by rw [show edgeMap d = z from hd]; exact isDegreewiseCocartesian_idInertRect k f hI)
  have hp : proj k = toNerve P := topologicalToNerve_eq_toNerve (tForget.{u} k)
  refine ⟨SSet.yonedaEquiv.symm d.edge, ?_, ?_⟩
  · rw [hp]
    exact isInertEdge_iff.2 ⟨_, _, f, hI, hdc⟩
  · rw [hp, hf]
    exact (symm_edge_comp_eq_nerveEdge_iff d f).2 hdc.1

private theorem exists_restrictionAlgebras {A X : SSet.{u}} [X.Quasicategory]
    (p : A ⟶ FinitePointed.nerve.{u}) (q : X ⟶ FinitePointed.nerve.{u})
    (he : categoricalEquivalences (restrictSections p q))
    (hp : ∀ e : (Δ[1] : SSet.{u}) ⟶ A, IsInertEdge p e → IsInertEdge (𝟙 _) (e ≫ p))
    (hs : ∀ e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}, IsInertEdge (𝟙 _) e →
      ∃ d : (Δ[1] : SSet.{u}) ⟶ A, IsInertEdge p d ∧ d ≫ p = e) :
    ∃ θ : (algebraSubcomplex (𝟙 _) q : SSet.{u}) ⟶ (algebraSubcomplex p q : SSet.{u}),
      θ ≫ (algebraSubcomplex p q).ι ≫ pullback.fst _ _ =
        (algebraSubcomplex (𝟙 _) q).ι ≫ pullback.fst _ _ ≫ (pre p).app X ∧
      categoricalEquivalences θ := by
  let R := restrictSections p q
  have hR : R ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (pre p).app X := pullback.lift_fst _ _ _
  have hProp (x : (overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk q)) _⦋0⦌) :
      operadMapProperty (𝟙 _) q (HomotopyCategory.mk x) ↔
      operadMapProperty p q (HomotopyCategory.mk (R.app (op ⦋0⦌) x)) := by
    let s := (overMappingSpaceVertexEquiv _ _ x).left
    have hVert : (overMappingSpaceVertexEquiv _ _ (R.app (op ⦋0⦌) x)).left = p ≫ s := by
      have hx := congrArg (functionSpaceVertexEquiv FinitePointed.nerve X)
        (functionSpaceVertexEquiv_symm_fst x)
      rw [Equiv.apply_symm_apply] at hx
      rw [← functionSpaceVertexEquiv_symm_fst, Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_pre,
        ← hx]
      exact ConcreteCategory.congr_hom (congr_app hR _) x
    change IsOperadMap (𝟙 _) q s ↔ IsOperadMap p q
      (overMappingSpaceVertexEquiv _ _ (R.app (op ⦋0⦌) x)).left
    rw [hVert]
    refine ⟨fun H ↦ (show IsOperadMap p (𝟙 _) p from ⟨Category.comp_id _, hp⟩).comp H, ?_⟩
    intro H
    refine ⟨Over.w (overMappingSpaceVertexEquiv _ _ x), fun e hinert ↦ ?_⟩
    obtain ⟨d, hd, rfl⟩ := hs e hinert
    rw [Category.assoc]
    exact H.2 _ hd
  let θ : (algebraSubcomplex (𝟙 _) q : SSet.{u}) ⟶ (algebraSubcomplex p q : SSet.{u}) :=
    Subcomplex.lift ((algebraSubcomplex (𝟙 _) q).ι ≫ R)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      (hProp x.val).1 ((mem_fullSubcategory_obj_zero _ x.val).1 x.property))
  refine ⟨θ, ?_, ?_⟩
  · have hθ : θ ≫ (algebraSubcomplex p q).ι = (algebraSubcomplex (𝟙 _) q).ι ≫ R :=
      Subcomplex.lift_ι _ _
    rw [← Category.assoc, hθ, Category.assoc, hR]
  · exact AccessibleLocalization.categoricalEquivalences_fullSubcategory_of_iff
      (operadMapProperty (𝟙 _) q) (operadMapProperty p q) R he hProp
      (fun ⟨i⟩ ↦ (operadMapProperty p q).prop_iff_of_iso i)

/-- Equivalences on both function spaces give one on algebra categories. -/
private theorem exists_restrictionAlgebras_of_pre {A X : SSet.{u}} [X.Quasicategory]
    (p : A ⟶ FinitePointed.nerve.{u}) (q : X ⟶ FinitePointed.nerve.{u})
    (hq : IsCocartesianFibration q)
    (hX : categoricalEquivalences ((pre p).app X))
    (hS : categoricalEquivalences ((pre p).app FinitePointed.nerve.{u}))
    (hs : ∀ e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}, IsInertEdge (𝟙 _) e →
      ∃ d : (Δ[1] : SSet.{u}) ⟶ A, IsInertEdge p d ∧ d ≫ p = e) :
    ∃ θ : (algebraSubcomplex (𝟙 _) q : SSet.{u}) ⟶ (algebraSubcomplex p q : SSet.{u}),
      θ ≫ (algebraSubcomplex p q).ι ≫ pullback.fst _ _ =
        (algebraSubcomplex (𝟙 _) q).ι ≫ pullback.fst _ _ ≫ (pre p).app X ∧
      categoricalEquivalences θ := by
  refine exists_restrictionAlgebras p q (restrictSections_categoricalEquivalences p q hq hX hS) ?_ hs
  intro e he
  refine ⟨?_, ?_⟩
  · simpa only [Category.comp_id] using he.1
  · exact (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
      fun _ _ c sq _ ↦ CommSq.HasLift.mk' ⟨c, by simpa only [Category.comp_id] using sq.w.symm,
        Category.comp_id _⟩

/-- Higher Algebra, Corollary 5.1.1.7. If the unary mapping spaces are
`(n - 1)`-truncated and `k > n ≥ 1`, restriction along the little-cubes projection
gives an equivalence from commutative algebras to little `k`-cubes algebras. -/
public theorem littleCubesAlgebrasTruncated : HASpec.littleCubesAlgebrasTruncated.{u} := by
  unfold HASpec.littleCubesAlgebrasTruncated
  dsimp only
  intro X _ q hq ho n hn h k hk
  have hn₀ : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have ht := truncated_mappingSpaces q hq ho hn₀ h
  have hp := littleCubes_boundary_lifts.{u} hn₀ hk
  have : (E.{u} k).Quasicategory := topologicalNerve_quasicategory (tE k)
  exact exists_restrictionAlgebras_of_pre (proj k) q hq
    (categoricalEquivalences_pre_of_boundary_lifts hn₀ ht.1 _ hp ht.2.1)
    (categoricalEquivalences_pre_of_boundary_lifts hn₀ ht.1 _ hp ht.2.2)
    (littleCubes_inert_lift k)

end HABook
