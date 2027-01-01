module

public import HigherAlgebra.FinitePointed.Zero
public import HigherAlgebra.Module.NullArrowRestriction
public import HigherAlgebra.Operad.InfinityOperad
public import LeanFormalizations.Quasicategories.WeakContractibility
import all HigherAlgebra.Module.NullArrowRestriction
import HigherAlgebra.Module.InertFiberObjects
import HigherAlgebra.Module.OperadicModuleTildeAlgebras.CommaFibers
import HigherAlgebra.Operad.Generalized.FamilyAlgebraFibrations
import HigherAlgebra.Operad.BifunctorEdges
import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen.FlatCriterion
import HigherAlgebra.Operad.FinalObjects
import HigherAlgebra.Quasicategory.FullSubcategoryCartesian
import all HigherAlgebra.Quasicategory.RestrictedEquivalences
import HigherAlgebra.Quasicategory.CocartesianPrecomposition
import HigherAlgebra.SimplicialSet.FullSubcomplexEquivalence
import HigherToposTheory.Chapter2.HFinalInvariance
import all HigherToposTheory.Chapter2.BifibrationStrictFibers
import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter6.ArrowSquares
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter4.WeakExponentialLimit.EndReadback
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.RightExactInitialVertices

import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Evaluation of null arrows

For a pointed ∞-operad, the space of null arrows between any two objects is contractible.
Evaluation at both endpoints is a categorical fibration that preserves Cartesian edges over
source evaluation. Over a fixed source it is a left fibration with contractible fibers.
Precomposing with the paired endpoint map compares the two pushforwards and restricts to an
equivalence on the full subcategories of operadic algebras.
-/

public section

open CategoryTheory HigherAlgebra.Operad HigherAlgebra.Quasicategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.Module.OperadicModuleTildeAlgebras (Arr KO e₀ e₁ v0 v1)
open HigherToposTheory (baseChangeMap baseChangeMap_fst baseChangeMap_snd bifibrationFiber bifibrationFiberProj
  fullSubcategory IsCartesianEdge IsCartesianFibration IsDegenerateEdge IsEquivalenceEdge
  mem_fullSubcategory_obj_zero
  isIso_homMk_iff_nonempty_invStruct nerveEdge)
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen (IsCosieve leftFibrations_of_isCosieve)
open HigherToposTheory.SimplicialMap (isHFinal_iff_isFinal isHInitial_iff_isInitial
  isHInitial_iff_of_homotopyCategoryIso)
open LeanFormalizations.Quasicategories (IsInitial IsPointed IsWeaklyContractible
  isInitial_iff_rlp_monomorphisms_rightMappingSpace isIso_toKanHomotopyCategory_map_iff_of_kan
  isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map
  isWeaklyContractible_iff_rlp_monomorphisms rightMappingSpace rightMappingSpace_kanComplex
  rightMappingSpaceVertexEquiv cylinderMappingFiber cylinderMappingFiberVertexEquiv
  homMk_eq_iff_nonempty_cylinderMappingFiberEdge homotopic_iff_homMk_eq
  rightMappingSpaceToCylinderFiber hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber
  arrowEndpoint arrowEndpoints cylinderMappingFiberInclusion quasicategoryIsofibrations_arrowEndpoints
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms kanComplex_pullback_of_leftFibrations)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge
  unitHomEquiv_curry'_evaluatedEdge)
open HigherToposTheory.SliceClassification (sourceMap targetMap arrowClass sourceMap_comp_arrowClass)

open scoped Simplicial

universe u

namespace HigherAlgebra.Module

variable {O : SSet.{u}} [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}}

/-- HA 3.3.3.11. Precomposition with an inert arrow to an object over `⟨0⟩` identifies the
space of null arrows with the space of maps from an initial object. -/
theorem isWeaklyContractible_nullMappingSpace (hr : IsInfinityOperad r) (hO : IsPointed O)
    {M N : FinitePointed.{u}} {x y : O _⦋0⦌}
    (hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    (hy : r.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) :
    IsWeaklyContractible (mappingSpaceOver r x y
      (FinitePointed.zero_isZero_obj.from_ M ≫ FinitePointed.zero_isZero_obj.to_ N) : SSet.{u}) := by
  let zero := FinitePointed.zero_isZero_obj.{u}
  obtain ⟨z, e, he⟩ := hr.1 M (FinitePointed.obj 0) (zero.from_ M) (fun i ↦ i.down.elim0) x hx
  obtain ⟨φ, hφ⟩ := he.exists_hasSimplicialHomotopyInverse (zero.to_ N) hy
  apply (isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map φ
    ((isIso_toKanHomotopyCategory_map_iff_of_kan φ).2 hφ)).1
  have htop : mappingSpaceOver r z y (zero.to_ N) = ⊤ := by
    apply top_unique
    intro n a _ i
    obtain ⟨g, hg⟩ := exists_edgeOver (rightMappingSpaceVertexEquiv z y
      ((rightMappingSpace z y).map i.op a)) he.1.target hy
    rwa [zero.eq_of_src g (zero.to_ N)] at hg
  rw [htop]
  let : (rightMappingSpace z y).KanComplex := rightMappingSpace_kanComplex z y
  apply (isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map
    (Subcomplex.topIso (rightMappingSpace z y)).hom (by infer_instance)).2
  apply (isWeaklyContractible_iff_rlp_monomorphisms _).2
  exact (isInitial_iff_rlp_monomorphisms_rightMappingSpace z).1
    ((OperadicModuleTildeAlgebras.isInitial_iff_over_zero hr hO z).2 he.1.target) y

private noncomputable abbrev nullMorphism (M N : FinitePointed.{u}) : M ⟶ N :=
  FinitePointed.zero_isZero_obj.from_ M ≫ FinitePointed.zero_isZero_obj.to_ N

private theorem nullMorphism_toFun {M N : FinitePointed.{u}}
    (a : Option (ULift.{u} (Fin M.arity))) : (nullMorphism M N).toFun a = none := by
  change (FinitePointed.zero_isZero_obj.to_ N).toFun
    ((FinitePointed.zero_isZero_obj.from_ M).toFun a) = none
  cases (FinitePointed.zero_isZero_obj.from_ M).toFun a with
  | none => exact (FinitePointed.zero_isZero_obj.to_ N).map_point
  | some a => exact a.down.elim0

omit [O.Quasicategory] in
private theorem isNullEdge_iff_edgeOver {M N : FinitePointed.{u}} {x y : O _⦋0⦌} (e : Edge x y)
    (hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    (hy : r.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) :
    IsNullEdge r (SSet.yonedaEquiv.symm e.edge) ↔ EdgeOver r e (nullMorphism M N) := by
  constructor
  · rintro ⟨A, B, f, hf, hn⟩
    have h : EdgeOver r e f := (symm_edge_comp_eq_nerveEdge_iff e f).1 hf
    have hA : A = M := congrArg (fun a : FinitePointed.nerve.{u} _⦋0⦌ ↦ a.obj 0)
      (h.source.symm.trans hx)
    have hB : B = N := congrArg (fun a : FinitePointed.nerve.{u} _⦋0⦌ ↦ a.obj 0)
      (h.target.symm.trans hy)
    subst A
    subst B
    have hf' : f = nullMorphism M N :=
      Pointed.Hom.ext (funext fun a ↦ (hn a).trans (nullMorphism_toFun a).symm)
    rwa [hf'] at h
  · intro h
    exact ⟨M, N, nullMorphism M N, (symm_edge_comp_eq_nerveEdge_iff e _).2 h, nullMorphism_toFun⟩

private noncomputable abbrev nullCylinder (r : O ⟶ FinitePointed.nerve.{u}) (x y : O _⦋0⦌) :
    (cylinderMappingFiber x y).Subcomplex :=
  fullSubcategory _ fun v ↦
    IsNullEdge r (SSet.yonedaEquiv.symm
      (cylinderMappingFiberVertexEquiv x y (HomotopyCategory.objEquiv v)).edge)

private theorem isWeaklyContractible_nullCylinder (hr : IsInfinityOperad r) (hO : IsPointed O)
    (x y : O _⦋0⦌) : IsWeaklyContractible (nullCylinder r x y : SSet.{u}) := by
  let M : FinitePointed.{u} := (r.app (op ⦋0⦌) x).obj 0
  let N : FinitePointed.{u} := (r.app (op ⦋0⦌) y).obj 0
  have hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ M := ComposableArrows.ext₀ rfl
  have hy : r.app (op ⦋0⦌) y = ComposableArrows.mk₀ N := ComposableArrows.ext₀ rfl
  let R := rightMappingSpace x y
  let S := cylinderMappingFiber x y
  let P : ObjectProperty R.HomotopyCategory :=
    fun v ↦ EdgeOver r (rightMappingSpaceVertexEquiv x y (HomotopyCategory.objEquiv v))
      (nullMorphism M N)
  let Q : ObjectProperty S.HomotopyCategory :=
    fun v ↦ IsNullEdge r (SSet.yonedaEquiv.symm
      (cylinderMappingFiberVertexEquiv x y (HomotopyCategory.objEquiv v)).edge)
  have hQ {a b : S _⦋0⦌} (e : Edge a b) : Q (.mk a) ↔ Q (.mk b) := by
    let ca := cylinderMappingFiberVertexEquiv x y a
    let cb := cylinderMappingFiberVertexEquiv x y b
    have hclasses : HomotopyCategory.homMk ca = HomotopyCategory.homMk cb :=
      (homMk_eq_iff_nonempty_cylinderMappingFiberEdge ca cb).2 (by
        simpa only [ca, cb, Equiv.symm_apply_apply] using (show Nonempty (Edge a b) from ⟨e⟩))
    change IsNullEdge r (SSet.yonedaEquiv.symm ca.edge) ↔
      IsNullEdge r (SSet.yonedaEquiv.symm cb.edge)
    rw [isNullEdge_iff_edgeOver ca hx hy, isNullEdge_iff_edgeOver cb hx hy]
    constructor
    · intro h
      obtain ⟨t⟩ := (homotopic_iff_homMk_eq ca cb).2 hclasses
      have ht := (EdgeOver.id hx).comp t h
      rwa [Category.id_comp] at ht
    · intro h
      obtain ⟨t⟩ := (homotopic_iff_homMk_eq cb ca).2 hclasses.symm
      have ht := (EdgeOver.id hx).comp t h
      rwa [Category.id_comp] at ht
  let c := rightMappingSpaceToCylinderFiber x y
  have hPQ (a : R _⦋0⦌) : P (.mk a) ↔ Q (.mk (c.app (op ⦋0⦌) a)) := by
    change EdgeOver r (rightMappingSpaceVertexEquiv x y a) (nullMorphism M N) ↔
      IsNullEdge r (SSet.yonedaEquiv.symm (cylinderMappingFiberVertexEquiv x y (c.app _ a)).edge)
    have h := HigherToposTheory.WeakExponentialLimit.rightMappingSpaceToCylinderFiber_edge
      (SSet.yonedaEquiv.symm a)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    change (cylinderMappingFiberVertexEquiv x y (c.app _ a)).edge = _ at h
    rw [h, isNullEdge_iff_edgeOver _ hx hy]
  obtain ⟨comparison, _, hcomparison⟩ :=
    HigherAlgebra.SimplicialSet.exists_fullSubcategory_hasSimplicialHomotopyInverse
      (P := P) (Q := Q) (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y) @hQ hPQ
  let : (fullSubcategory R P : SSet.{u}).KanComplex :=
    inferInstanceAs ((mappingSpaceOver r x y (nullMorphism M N) : SSet.{u}).KanComplex)
  let : S.KanComplex := LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex x y
  let : (fullSubcategory S Q : SSet.{u}).KanComplex :=
    HigherAlgebra.SimplicialSet.kanComplex_fullSubcategory @hQ
  exact (isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map comparison
      ((isIso_toKanHomotopyCategory_map_iff_of_kan comparison).2 hcomparison)).1
    (isWeaklyContractible_nullMappingSpace hr hO hx hy)

private noncomputable abbrev operadBase (r : O ⟶ FinitePointed.nerve.{u}) :
    O.HomotopyCategory ⥤ FinitePointed.{u} :=
  mapHomotopyCategory r ⋙
    SSet.Truncated.HomotopyCategory.descOfTruncation (𝟙 ((SSet.truncation 2).obj FinitePointed.nerve))

omit [O.Quasicategory] in
private theorem operadBase_map_homMk (r : O ⟶ FinitePointed.nerve.{u}) {x y : O _⦋0⦌}
    (e : Edge x y) (f : (r.app (op ⦋0⦌) x).obj 0 ⟶ (r.app (op ⦋0⦌) y).obj 0)
    (h : EdgeOver r e f) : (operadBase r).map (HomotopyCategory.homMk e) = f := by
  change (SSet.Truncated.HomotopyCategory.descOfTruncation
    (𝟙 ((SSet.truncation 2).obj FinitePointed.nerve.{u}))).map
      (HomotopyCategory.homMk (e.map r)) = f
  let e' := e.map r
  have hEdge : nerve.homEquiv e' = f := by
    apply mk₁_injective
    refine (nerve.mk₁_homEquiv_apply e').trans ?_
    change ComposableArrows.mk₁ ((r.app (op ⦋1⦌) e.edge).hom) = ComposableArrows.mk₁ f
    rw [show r.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f from h]
    exact ComposableArrows.ext₁ rfl rfl rfl
  exact (SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _
    (e.map r).toTruncated).trans hEdge

omit [O.Quasicategory] in
private theorem evaluatedEdge_yoneda (v : (Arr O) _⦋0⦌) :
    SSet.yonedaEquiv.symm (evaluatedEdge v).edge =
      (functionSpaceVertexEquiv Δ[1] O).symm v := by
  apply (functionSpaceVertexEquiv Δ[1] O).injective
  rw [Equiv.apply_symm_apply]
  change SSet.unitHomEquiv _ (curry' _) = _
  exact unitHomEquiv_curry'_evaluatedEdge v

omit [O.Quasicategory] in
private theorem nullVertex_iff (v : (Arr O) _⦋0⦌) :
    allNullArrows r (.mk v) ↔ (operadBase r).map (arrowClass v) = nullMorphism _ _ := by
  change IsNullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm v) ↔ _
  rw [← evaluatedEdge_yoneda, isNullEdge_iff_edgeOver _ (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)]
  constructor
  · exact operadBase_map_homMk r (evaluatedEdge v) _
  · intro h
    obtain ⟨f, hf⟩ := exists_edgeOver (p := r) (evaluatedEdge v)
      (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
    have he := (operadBase_map_homMk r (evaluatedEdge v) f hf).symm.trans h
    rwa [he] at hf

omit [O.Quasicategory] in
private theorem nullVertex_of_isIso_source {a b : (Arr O) _⦋0⦌}
    (f : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) (hf : IsIso (sourceMap f))
    (ha : allNullArrows r (.mk a)) : allNullArrows r (.mk b) := by
  rw [nullVertex_iff] at ha ⊢
  have hs := congrArg (operadBase r).map (sourceMap_comp_arrowClass f)
  rw [Functor.map_comp, Functor.map_comp, ha] at hs
  let := hf
  rw [← cancel_epi ((operadBase r).map (sourceMap f)), hs]
  apply Pointed.Hom.ext
  funext x
  change ((operadBase r).map (targetMap f)).toFun
    ((nullMorphism _ _).toFun x) = (nullMorphism _ _).toFun (((operadBase r).map (sourceMap f)).toFun x)
  rw [nullMorphism_toFun, nullMorphism_toFun]
  exact ((operadBase r).map (targetMap f)).map_point

omit [O.Quasicategory] in
private theorem nullVertices_closedUnderIsomorphisms : (allNullArrows r).IsClosedUnderIsomorphisms := by
  constructor
  intro a b i ha
  let : IsIso i.hom := i.isIso_hom
  have hf : IsIso ((mapHomotopyCategory (arrowEndpoint O 0)).map i.hom) := inferInstance
  exact nullVertex_of_isIso_source i.hom hf ha

private theorem categoricalFibrations_nullArrowEndpoints :
    categoricalFibrations ((fullSubcategory (Arr O) (allNullArrows r)).ι ≫ arrowEndpoints O) := by
  let := nullVertices_closedUnderIsomorphisms (r := r)
  let : InnerFibration (snd O O) := inferInstance
  let : (O ⊗ O).Quasicategory := quasicategory_of_innerFibration (snd O O)
  exact categoricalFibrations.comp_mem _ _
    (HigherToposTheory.categoricalFibrations_fullSubcategory_ι _)
    (SSet.categoricalFibrations_of_quasicategoryIsofibrations (quasicategoryIsofibrations_arrowEndpoints O))

private noncomputable abbrev targetSource (O : SSet.{u}) :
    Arr O ⟶ O ⊗ O :=
  lift (arrowEndpoint O 1) (arrowEndpoint O 0)

private noncomputable abbrev sourceFiberInclusion (x : O _⦋0⦌) :
    bifibrationFiber (targetSource O) x ⟶ Arr O :=
  pullback.fst _ _

omit [O.Quasicategory] in
private theorem sourceFiberInclusion_source (x : O _⦋0⦌) :
    sourceFiberInclusion x ≫ arrowEndpoint O 0 = SSet.const x := by
  let a := sourceFiberInclusion x
  have h : a ≫ targetSource O ≫ snd O O = pullback.snd (targetSource O ≫ snd O O)
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ O) ≫ SSet.const x := pullback.condition
  calc
    a ≫ arrowEndpoint O 0 = a ≫ targetSource O ≫ snd O O :=
      congrArg (a ≫ ·) (CartesianMonoidalCategory.lift_snd _ _).symm
    _ = _ := h
    _ = _ := SSet.comp_const _ x

private noncomputable abbrev nullSourceFiber (r : O ⟶ FinitePointed.nerve.{u}) (x : O _⦋0⦌) :
    (bifibrationFiber (targetSource O) x).Subcomplex :=
  (fullSubcategory (Arr O) (allNullArrows r)).preimage (sourceFiberInclusion x)

private theorem isCosieve_nullSourceFiber (x : O _⦋0⦌) : IsCosieve (nullSourceFiber r x) := by
  intro n z hz
  let A := Arr O
  let a := sourceFiberInclusion x
  let t : A _⦋n⦌ := a.app (op ⦋n⦌) z
  have h₀ : allNullArrows r
      (.mk (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op t)) := by
    apply (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1
    change A.map _ t ∈ (fullSubcategory A (allNullArrows r)).obj (op ⦋0⦌)
    rw [← HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen.sset_nat_apply]
    exact hz
  change t ∈ (fullSubcategory A (allNullArrows r)).obj (op ⦋n⦌)
  intro v
  let d := SimplexCategory.mkOfLe (0 : Fin (n + 1)) (v.toOrderHom 0) (Fin.zero_le _)
  have h₁ : SimplexCategory.δ (1 : Fin 2) ≫ d = SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 := by
    ext j
    fin_cases j
    rfl
  have h₂ : SimplexCategory.δ (0 : Fin 2) ≫ d = v := by
    ext j
    fin_cases j
    rfl
  let k : Edge (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op t) (A.map v.op t) :=
    Edge.mk (A.map d.op t) (by
        change A.map (SimplexCategory.δ 1).op (A.map d.op t) = _
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, h₁]) (by
        change A.map (SimplexCategory.δ 0).op (A.map d.op t) = _
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, h₂])
  have he : SSet.yonedaEquiv.symm (k.map (arrowEndpoint O 0)).edge = SSet.const x := by
    have hd : SSet.yonedaEquiv (stdSimplex.map d ≫ SSet.yonedaEquiv.symm z ≫ a) = k.edge := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_naturality,
        Equiv.apply_symm_apply]
      exact HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen.sset_nat_apply a d.op z
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← hd, Equiv.symm_apply_apply,
      Category.assoc, Category.assoc, sourceFiberInclusion_source, SSet.comp_const, SSet.comp_const]
  have hEquiv : IsEquivalenceEdge (SSet.yonedaEquiv.symm (k.map (arrowEndpoint O 0)).edge) := by
    rw [he]
    exact (isIso_homMk_iff_nonempty_invStruct _).2
      (HigherToposTheory.nonempty_invStruct_of_isDegenerateEdge ⟨x, rfl⟩)
  have hf : IsIso (sourceMap (HomotopyCategory.homMk k)) := by
    change IsIso (HomotopyCategory.homMk (k.map (arrowEndpoint O 0)))
    exact (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).1 hEquiv
  exact nullVertex_of_isIso_source (HomotopyCategory.homMk k) hf h₀

private theorem isLeftFibration_nullSourceFiberProjection (x : O _⦋0⦌) :
    HigherToposTheory.IsLeftFibration ((nullSourceFiber r x).ι ≫ bifibrationFiberProj (targetSource O) x) := by
  let q := bifibrationFiberProj (targetSource O) x
  let i := (nullSourceFiber r x).ι
  have hq := (HigherToposTheory.isBifibration_arrowEndpoint O).isLeftFibration_fiberProj x
  exact (HigherToposTheory.isLeftFibration_iff_leftFibrations (i ≫ q)).2
    (LeanFormalizations.Quasicategories.leftFibrations.comp_mem _ _
      (leftFibrations_of_isCosieve (isCosieve_nullSourceFiber (r := r) x))
      ((HigherToposTheory.isLeftFibration_iff_leftFibrations q).1 hq))

omit [O.Quasicategory] in
private theorem isPullback_cylinderMappingFiber_targetSource (x y : O _⦋0⦌) :
    IsPullback (cylinderMappingFiberInclusion x y)
      (pullback.snd (arrowEndpoints O) (SSet.const (Y := O ⊗ O) (x, y))) (targetSource O)
        (lift (SSet.const y : (Δ[0] : SSet.{u}) ⟶ O) (SSet.const x)) := by
  refine (IsPullback.of_hasPullback (arrowEndpoints O) (SSet.const (Y := O ⊗ O) (x, y))).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (β_ O O) rfl rfl ?_ ?_
  · change arrowEndpoints O ≫ (β_ O O).hom = 𝟙 _ ≫ targetSource O
    rw [Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst, arrowEndpoints,
        CartesianMonoidalCategory.lift_snd, targetSource, CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd, arrowEndpoints,
        CartesianMonoidalCategory.lift_fst, targetSource, CartesianMonoidalCategory.lift_snd]
  · change SSet.const (Y := O ⊗ O) (x, y) ≫ (β_ O O).hom =
      𝟙 _ ≫ lift (SSet.const y) (SSet.const x)
    rw [Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst,
        CartesianMonoidalCategory.lift_fst]
      exact SSet.const_comp (Y := O ⊗ O) (x, y) (snd O O)
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
        CartesianMonoidalCategory.lift_snd]
      exact SSet.const_comp (Y := O ⊗ O) (x, y) (fst O O)

omit [O.Quasicategory] in
private theorem nullCylinder_eq_preimage (x y : O _⦋0⦌) :
    nullCylinder r x y = (fullSubcategory (Arr O) (allNullArrows r)).preimage
      (cylinderMappingFiberInclusion x y) := by
  ext n z
  let i := cylinderMappingFiberInclusion x y
  change (∀ v : ⦋0⦌ ⟶ n.unop, IsNullEdge r (SSet.yonedaEquiv.symm
    (evaluatedEdge (i.app _ ((cylinderMappingFiber x y).map v.op z))).edge)) ↔
    ∀ v : ⦋0⦌ ⟶ n.unop, IsNullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm
      ((Arr O).map v.op (i.app n z)))
  simp only [evaluatedEdge_yoneda, HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen.sset_nat_apply]

private theorem trivialKanFibrations_nullSourceFiberProjection (hr : IsInfinityOperad r)
    (hO : IsPointed O) (x : O _⦋0⦌) :
    HigherToposTheory.trivialKanFibrations
      ((nullSourceFiber r x).ι ≫ bifibrationFiberProj (targetSource O) x) := by
  let U := nullSourceFiber r x
  let q := bifibrationFiberProj (targetSource O) x
  let N := fullSubcategory (Arr O) (allNullArrows r)
  have hL := isLeftFibration_nullSourceFiberProjection (r := r) x
  apply HigherToposTheory.trivialKanFibrations_of_isLeftFibration_of_contractibleFibers _ hL
  intro t
  let y := SSet.yonedaEquiv t
  have ht : t = SSet.const y := by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  let F := pullback (U.ι ≫ q) (SSet.const y : (Δ[0] : SSet.{u}) ⟶ O)
  rw [ht]
  have sq := (HigherToposTheory.isPullback_baseChangeMap
    (r := U.ι) (q := q) rfl (SSet.const y : (Δ[0] : SSet.{u}) ⟶ O)).paste_horiz
      (N.isPullback_fromPreimage (sourceFiberInclusion x))
  let e : pullback q (SSet.const y : (Δ[0] : SSet.{u}) ⟶ O) ≅ cylinderMappingFiber x y :=
    IsPullback.isoIsPullback _ _
      (HigherToposTheory.isPullback_bifibrationIteratedFiber (targetSource O) y x)
      (isPullback_cylinderMappingFiber_targetSource x y)
  have sq' : IsPullback (pullback.fst (U.ι ≫ q) (SSet.const y) ≫
      N.fromPreimage (sourceFiberInclusion x)) (baseChangeMap (r := U.ι) (q := q) rfl
        (SSet.const y) ≫ e.hom) N.ι (cylinderMappingFiberInclusion x y) :=
    sq.of_iso (Iso.refl F) (Iso.refl (N : SSet.{u})) e (Iso.refl (Arr O))
    (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by rw [Iso.refl_hom, Category.id_comp])
    (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by
      rw [Iso.refl_hom, Category.comp_id]
      exact (IsPullback.isoIsPullback_hom_fst _ _
        (HigherToposTheory.isPullback_bifibrationIteratedFiber (targetSource O) y x)
        (isPullback_cylinderMappingFiber_targetSource x y)).symm)
  let k : F ≅ (nullCylinder r x y : SSet.{u}) :=
    sq'.isoIsPullback _ _ (N.isPullback_fromPreimage (cylinderMappingFiberInclusion x y)) ≪≫
      Subcomplex.eqToIso (nullCylinder_eq_preimage (r := r) x y).symm
  have hF := (isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map k.hom
    (by infer_instance)).2 (isWeaklyContractible_nullCylinder hr hO x y)
  let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let : F.KanComplex := kanComplex_pullback_of_leftFibrations _
    ((HigherToposTheory.isLeftFibration_iff_leftFibrations _).1 hL) _
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms (terminal.from F)
    ((isWeaklyContractible_iff_rlp_monomorphisms F).1 hF)

private theorem categoricalEquivalences_nullSourceFiberMap (hr : IsInfinityOperad r)
    (hO : IsPointed O) (x : O _⦋0⦌) :
    HigherToposTheory.SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := (fullSubcategory (Arr O) (allNullArrows r)).ι ≫ targetSource O)
        (q := snd O O) rfl (SSet.const x : (Δ[0] : SSet.{u}) ⟶ O)) := by
  let N := fullSubcategory (Arr O) (allNullArrows r)
  let f := N.ι ≫ targetSource O
  let t : (Δ[0] : SSet.{u}) ⟶ O := SSet.const x
  let U := nullSourceFiber r x
  let q := U.ι ≫ bifibrationFiberProj (targetSource O) x
  let q' := bifibrationFiberProj f x
  have sq : IsPullback (N.fromPreimage (sourceFiberInclusion x)) q f (lift (𝟙 O) (SSet.const x)) :=
    (N.isPullback_fromPreimage (sourceFiberInclusion x)).paste_vert
      (HigherToposTheory.isPullback_bifibrationFiberProj (targetSource O) x)
  let e : bifibrationFiber f x ≅ (U : SSet.{u}) :=
    IsPullback.isoIsPullback _ _ (HigherToposTheory.isPullback_bifibrationFiberProj f x) sq
  have he : e.hom ≫ q = q' :=
    IsPullback.isoIsPullback_hom_snd _ _ (HigherToposTheory.isPullback_bifibrationFiberProj f x) sq
  have ht : HigherToposTheory.trivialKanFibrations q' := by
    rw [← he]
    exact HigherToposTheory.trivialKanFibrations.comp_mem _ _
      (HigherToposTheory.trivialKanFibrations.of_isIso _)
      (trivialKanFibrations_nullSourceFiberProjection hr hO x)
  let j := (HigherToposTheory.isPullback_insertSecondVertex O x).isoPullback
  let p : pullback (snd O O) t ⟶ O := pullback.fst _ _ ≫ fst _ _
  have hp : j.hom ≫ p = 𝟙 _ := by
    dsimp only [p, j]
    rw [← Category.assoc, IsPullback.isoPullback_hom_fst, CartesianMonoidalCategory.lift_fst]
  let : IsIso p := ⟨j.hom,
    (cancel_epi j.hom).1 (by rw [← Category.assoc, hp, Category.id_comp, Category.comp_id]), hp⟩
  apply HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply categoricalEquivalences.of_postcomp _ p (categoricalEquivalences.of_isIso _)
  change categoricalEquivalences (baseChangeMap rfl t ≫ pullback.fst _ _ ≫ fst _ _)
  rw [HigherToposTheory.baseChangeMap_fst_assoc]
  exact HigherToposTheory.categoricalEquivalences_of_trivialKanFibrations ht

private theorem trivialKanFibrations_targetSource_null (hr : IsInfinityOperad r) (hO : IsPointed O) :
    HigherToposTheory.trivialKanFibrations
      ((fullSubcategory (Arr O) (allNullArrows r)).ι ≫ targetSource O) := by
  let N := fullSubcategory (Arr O) (allNullArrows r)
  let f := N.ι ≫ targetSource O
  let q := snd O O
  have hq : HigherToposTheory.IsBifibration (𝟙 (O ⊗ O)) := by
    refine ⟨(HigherToposTheory.isCartesianFibration_of_isIso (𝟙 (O ⊗ O))).innerFibration, ?_, ?_⟩
    all_goals
      intro n a b sq _
      exact CommSq.HasLift.mk' ⟨b, sq.w.symm.trans (Category.comp_id _), Category.comp_id _⟩
  have hA := HigherToposTheory.isBifibration_arrowEndpoint O
  have hsource : (targetSource O) ≫ q = arrowEndpoint O 0 :=
    CartesianMonoidalCategory.lift_snd _ _
  have hAcart : IsCartesianFibration (arrowEndpoint O 0) := by
    rw [← hsource]
    exact hA.isCartesianFibration_snd
  have hP : IsClosedUnderCartesianSources (arrowEndpoint O 0) (allNullArrows r) := by
    rw [← evalAtVertex_eq]
    exact isClosedUnderCartesianSources_null
  have hN : IsCartesianFibration (f ≫ q) := by
    rw [Category.assoc, hsource]
    exact isCartesianFibration_fullSubcategory_ι_comp hAcart hP
  have hqcart : IsCartesianFibration q := by
    rw [← Category.id_comp q]
    exact hq.isCartesianFibration_snd
  have hEv : ∀ e : (Δ[1] : SSet.{u}) ⟶ (N : SSet.{u}),
      IsCartesianEdge (f ≫ q) e → IsCartesianEdge q (e ≫ f) := by
    intro e he
    rw [Category.assoc, hsource] at he
    have he' := (isCartesianEdge_fullSubcategory_ι_comp_iff hAcart hP).1 he
    rw [← hsource] at he'
    have h := (hA.isCartesianEdge_snd_iff (e ≫ N.ι)).1 he'
    have h' := (hq.isCartesianEdge_snd_iff (e ≫ f))
    rw [Category.id_comp q, Category.id_comp (fst O O)] at h'
    exact h'.2 (by rw [Category.assoc, Category.assoc]; exact h)
  have hf := HigherToposTheory.categoricalEquivalence_of_cartesianFibration_vertexFibers
    f q hN hqcart hEv (categoricalEquivalences_nullSourceFiberMap hr hO)
  have hcat : categoricalFibrations f := by
    have hw : arrowEndpoints O ≫ (β_ O O).hom = targetSource O := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst, arrowEndpoints,
          CartesianMonoidalCategory.lift_snd, targetSource, CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd, arrowEndpoints,
          CartesianMonoidalCategory.lift_fst, targetSource, CartesianMonoidalCategory.lift_snd]
    change categoricalFibrations (N.ι ≫ targetSource O)
    rw [← hw, ← Category.assoc]
    exact categoricalFibrations.comp_mem _ _ categoricalFibrations_nullArrowEndpoints
      (categoricalFibrations.of_isIso _)
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms,
    ← SSet.categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨hcat, hf.categoricalEquivalences⟩

/-- HA 3.3.3.3. The source and target of a null arrow form a trivial Kan fibration. -/
theorem trivialKanFibrations_nullArrowEvaluation (hr : IsInfinityOperad r) (hO : IsPointed O) :
    HigherToposTheory.trivialKanFibrations
      (lift ((nullArrows r).ι ≫ e₀ r) ((nullArrows r).ι ≫ e₁ r)) := by
  let N := fullSubcategory (Arr O) (allNullArrows r)
  have hN : N ≤ KO r := by
    have hi : Subcomplex.range N.ι ≤ KO r :=
      HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun v ↦
        semiInertEdgeMap_of_isNullEdge hr (prop_fullSubcategory v)
    intro n s hs
    exact hi n ⟨⟨s, hs⟩, rfl⟩
  obtain ⟨iso, hi⟩ := exists_iso_fullSubcategory hN
  let e : (N : SSet.{u}) ≅ (nullArrows r : SSet.{u}) := iso
  have he : e.hom ≫ (nullArrows r).ι ≫ (KO r).ι = N.ι := hi
  have he' : e.inv ≫ N.ι = (nullArrows r).ι ≫ (KO r).ι := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hw : e.inv ≫ (N.ι ≫ targetSource O) ≫ (β_ O O).hom =
      lift ((nullArrows r).ι ≫ e₀ r) ((nullArrows r).ι ≫ e₁ r) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.braiding_hom_fst,
        Category.assoc, targetSource, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
        he', Category.assoc, e₀, evalAtVertex_eq, CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
        Category.assoc, targetSource, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
        he', Category.assoc, e₁, evalAtVertex_eq, CartesianMonoidalCategory.lift_snd]
  rw [← hw]
  let : IsIso e.inv := e.isIso_inv
  exact HigherToposTheory.trivialKanFibrations.comp_mem _ _
    (HigherToposTheory.trivialKanFibrations.of_isIso _)
    (HigherToposTheory.trivialKanFibrations.comp_mem _ _
      (trivialKanFibrations_targetSource_null hr hO) (HigherToposTheory.trivialKanFibrations.of_isIso _))

end HigherAlgebra.Module

open HigherAlgebra.Module.OperadicModuleTildeAlgebras (FiberPreservesInert IsPushforward
  overMappingSpaceHomEquiv_naturality)
open HigherToposTheory (overMappingSpace overMappingSpaceHomEquiv overMappingSpaceVertexEquiv
  trivialKanFibrations)
open LeanFormalizations.Quasicategories (functionSpaceIsoClass_eq_of_coherentCylinder)

namespace HigherAlgebra.Module

noncomputable section

variable {O C K P : SSet.{u}} {a b : K ⟶ O} {q : C ⟶ O} {π : P ⟶ O}
  {ev : pullback π a ⟶ C} {hev : ev ≫ q = pullback.snd π a ≫ b}

private theorem changeParameter_comp {X Y Z : SSet.{u}} {f : X ⟶ O} {g : Y ⟶ O} {h : Z ⟶ O}
    (m : X ⟶ Y) (n : Y ⟶ Z) (hm : m ≫ g = f) (hn : n ≫ h = g) (a : K ⟶ O)
    (w : (m ≫ n) ≫ h = f) :
    baseChangeMap hm a ≫ baseChangeMap hn a = baseChangeMap w a := by
  apply pullback.hom_ext
  · rw [Category.assoc, baseChangeMap_fst, ← Category.assoc, baseChangeMap_fst,
      Category.assoc, baseChangeMap_fst]
  · rw [Category.assoc, baseChangeMap_snd, baseChangeMap_snd, baseChangeMap_snd]

private theorem changeParameter_id {X : SSet.{u}} (f : X ⟶ O) (a : K ⟶ O) :
    baseChangeMap (Category.id_comp f) a = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [baseChangeMap_fst, Category.comp_id, Category.id_comp]
  · rw [baseChangeMap_snd, Category.id_comp]

set_option maxHeartbeats 500000 in
/-- HA 3.3.3.7 before imposing the inert conditions. Precompose with the paired evaluation
`(e′₀, e′₁)`, which is a trivial Kan fibration by HA 3.3.3.3. Target evaluation alone need
not be a trivial Kan fibration. -/
theorem exists_categoricalEquivalences_nullArrowPushforward
    [O.Quasicategory] [C.Quasicategory] [P.Quasicategory] [InnerFibration q]
    (hp : trivialKanFibrations (lift a b)) (hP : IsPushforward K a b q P π ev hev) :
    let F := overMappingSpace (Over.mk (𝟙 O)) (Over.mk q)
    let D := F ⊗ O
    let evalF := (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) F (𝟙 F)).val
    ∃ (φ : D ⟶ P) (hφ : φ ≫ π = snd F O),
      pullback.map (snd F O) a π a φ (𝟙 K) (𝟙 O)
          (by rw [hφ, Category.comp_id]) (by rw [Category.comp_id, Category.id_comp]) ≫ ev =
        lift (pullback.snd (snd F O) a ≫ b) (pullback.fst (snd F O) a ≫ fst F O) ≫ evalF ∧
        categoricalEquivalences φ := by
  intro F D evalF
  let p := lift a b
  obtain ⟨s, H, hs, hH₀, hH₁, hHbase⟩ :=
    exists_coherentSection_of_rlp_monomorphisms
      ((HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms.le _ hp))
  have hsa : s ≫ a = fst O O := by
    have h := congrArg (· ≫ fst O O) hs
    rwa [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp] at h
  have hsb : s ≫ b = snd O O := by
    have h := congrArg (· ≫ snd O O) hs
    rwa [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp] at h
  have hevalF : evalF ≫ q = fst O F := by
    exact ((overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) F (𝟙 F)).property).trans
      (Category.comp_id _)
  let E (Y : SSet.{u}) (f : Y ⟶ O) :
      {g : Y ⟶ P // g ≫ π = f} ≃
        {v : pullback f a ⟶ C // v ≫ q = pullback.snd f a ≫ b} :=
    Equiv.ofBijective (fun g ↦ ⟨baseChangeMap g.property a ≫ ev, by
      rw [Category.assoc, hev, ← Category.assoc, baseChangeMap_snd]⟩) (hP Y f)
  let d := snd F O
  let φOver := (E D d).symm ⟨lift (pullback.snd d a ≫ b) (pullback.fst d a ≫ fst F O) ≫ evalF, by
    rw [Category.assoc, hevalF, CartesianMonoidalCategory.lift_fst]⟩
  let φ := φOver.val
  have hφ := φOver.property
  have hφε : baseChangeMap hφ a ≫ ev =
      lift (pullback.snd d a ≫ b) (pullback.fst d a ≫ fst F O) ≫ evalF :=
    congrArg Subtype.val ((E D d).apply_symm_apply _)
  let sec : O ⊗ P ⟶ K := lift (snd O P ≫ π) (fst O P) ≫ s
  have hseca : sec ≫ a = snd O P ≫ π := by
    rw [Category.assoc, hsa, CartesianMonoidalCategory.lift_fst]
  have hsecb : sec ≫ b = fst O P := by
    rw [Category.assoc, hsb, CartesianMonoidalCategory.lift_snd]
  let l : O ⊗ P ⟶ pullback π a := pullback.lift (snd O P) sec hseca.symm
  let g₀ := (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) P).symm
    ⟨l ≫ ev, by
      change (l ≫ ev) ≫ q = fst O P ≫ 𝟙 O
      rw [Category.assoc, hev, ← Category.assoc, pullback.lift_snd, hsecb, Category.comp_id]⟩
  let g : P ⟶ D := lift g₀ π
  have hg : g ≫ d = π := CartesianMonoidalCategory.lift_snd _ _
  have hgε : (O ◁ g₀) ≫ evalF = l ≫ ev := by
    have he := overMappingSpaceHomEquiv_naturality (Over.mk (𝟙 O)) (Over.mk q) g₀ (𝟙 F)
    rw [Category.comp_id] at he
    exact he.symm.trans (congrArg Subtype.val
      ((overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) P).apply_symm_apply _))
  have hφg₀ : φ ≫ g₀ = fst F O := by
    apply (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) D).injective
    apply Subtype.ext
    rw [overMappingSpaceHomEquiv_naturality]
    have he := overMappingSpaceHomEquiv_naturality (Over.mk (𝟙 O)) (Over.mk q) (fst F O) (𝟙 F)
    rw [Category.comp_id] at he
    rw [he]
    rw [show (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) P g₀).val = l ≫ ev
      from congrArg Subtype.val ((overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) P).apply_symm_apply _)]
    let m : O ⊗ D ⟶ pullback d a :=
      pullback.lift (snd O D) (lift (snd O D ≫ d) (fst O D) ≫ s)
        (by rw [Category.assoc, hsa, CartesianMonoidalCategory.lift_fst])
    have hmF : m ≫ pullback.fst d a = snd O D := pullback.lift_fst _ _ _
    have hmS : m ≫ pullback.snd d a = lift (snd O D ≫ d) (fst O D) ≫ s :=
      pullback.lift_snd _ _ _
    have hcomp : (O ◁ φ) ≫ l = m ≫ baseChangeMap hφ a := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, CartesianMonoidalCategory.whiskerLeft_snd,
          Category.assoc, baseChangeMap_fst, ← Category.assoc, hmF]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, baseChangeMap_snd, hmS]
        dsimp only [sec]
        rw [← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
            CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, hφ,
            CartesianMonoidalCategory.lift_fst]
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
            CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_snd]
    change (O ◁ φ) ≫ l ≫ ev = (O ◁ fst F O) ≫ evalF
    rw [← Category.assoc, hcomp, Category.assoc, hφε, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc, hmS,
        Category.assoc, hsb, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerLeft_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc, hmF,
        CartesianMonoidalCategory.whiskerLeft_snd]
  have hφg : φ ≫ g = 𝟙 D := by
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [g]
      rw [Category.assoc, CartesianMonoidalCategory.lift_fst, hφg₀, Category.id_comp]
    · rw [Category.assoc, hg, hφ, Category.id_comp]
  let I := coherentIso.{u}
  let B := P ⊗ I
  let bπ : B ⟶ O := fst P I ≫ π
  let A := pullback bπ a
  let H_A : A ⟶ K := lift (pullback.snd bπ a) (pullback.fst bπ a ≫ snd P I) ≫ H
  have hHa : H ≫ a = fst K I ≫ a := by
    have h := congrArg (· ≫ fst O O) hHbase
    rwa [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst] at h
  have hHb : H ≫ b = fst K I ≫ b := by
    have h := congrArg (· ≫ snd O O) hHbase
    rwa [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd] at h
  let L : A ⟶ pullback π a := pullback.lift (pullback.fst bπ a ≫ fst P I) H_A (by
    dsimp only [H_A]
    rw [Category.assoc _ H a, hHa, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
      Category.assoc, pullback.condition])
  let ηOver := (E B bπ).symm ⟨L ≫ ev, by
    rw [Category.assoc, hev, ← Category.assoc, pullback.lift_snd]
    dsimp only [H_A]
    rw [Category.assoc, hHb, ← Category.assoc, CartesianMonoidalCategory.lift_fst]⟩
  let η := ηOver.val
  have hη := ηOver.property
  have hηε : baseChangeMap hη a ≫ ev = L ≫ ev :=
    congrArg Subtype.val ((E B bπ).apply_symm_apply _)
  let endpt (i : I _⦋0⦌) : P ⟶ B := lift (𝟙 P) (SSet.const i)
  have hend (i : I _⦋0⦌) : endpt i ≫ bπ = π := by
    dsimp only [endpt, bπ]
    rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
  have hrestrict (i : I _⦋0⦌) (w : (endpt i ≫ η) ≫ π = π) :
      baseChangeMap w a ≫ ev = baseChangeMap (hend i) a ≫ L ≫ ev := by
    rw [← changeParameter_comp _ _ (hend i) hη _ w, Category.assoc, hηε]
  have hHrestrict (i : I _⦋0⦌) :
      baseChangeMap (hend i) a ≫ H_A =
        pullback.snd π a ≫ (lift (𝟙 K) (SSet.const i) ≫ H) := by
    dsimp only [H_A]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, baseChangeMap_snd,
        Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
    · dsimp only [endpt]
      rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
        baseChangeMap_fst, Category.assoc, CartesianMonoidalCategory.lift_snd,
        Category.assoc, SSet.comp_const, CartesianMonoidalCategory.lift_snd,
        SSet.comp_const]
  have hη₁ : endpt coherentIso.x₁ ≫ η = 𝟙 P := by
    have w : (endpt coherentIso.x₁ ≫ η) ≫ π = π := by rw [Category.assoc, hη, hend]
    apply congrArg Subtype.val ((E P π).injective (a₁ := ⟨endpt coherentIso.x₁ ≫ η, w⟩)
      (a₂ := ⟨𝟙 P, Category.id_comp _⟩) (Subtype.ext ?_))
    change baseChangeMap w a ≫ ev =
      baseChangeMap (Category.id_comp π) a ≫ ev
    have hL : baseChangeMap (hend coherentIso.x₁) a ≫ L = 𝟙 _ := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, baseChangeMap_fst, Category.assoc]
        dsimp only [endpt]
        rw [CartesianMonoidalCategory.lift_fst, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, hHrestrict, hH₁, Category.comp_id, Category.id_comp]
    rw [hrestrict, ← Category.assoc, hL, changeParameter_id]
  have hη₀ : endpt coherentIso.x₀ ≫ η = g ≫ φ := by
    have w : (endpt coherentIso.x₀ ≫ η) ≫ π = π := by rw [Category.assoc, hη, hend]
    have w' : (g ≫ φ) ≫ π = π := by rw [Category.assoc, hφ, hg]
    apply congrArg Subtype.val ((E P π).injective (a₁ := ⟨endpt coherentIso.x₀ ≫ η, w⟩)
      (a₂ := ⟨g ≫ φ, w'⟩) (Subtype.ext ?_))
    change baseChangeMap w a ≫ ev =
      baseChangeMap w' a ≫ ev
    rw [hrestrict, ← changeParameter_comp _ _ hg hφ _ w', Category.assoc, hφε,
      ← Category.assoc, ← Category.assoc]
    have hcomp : baseChangeMap hg a ≫
        lift (pullback.snd d a ≫ b) (pullback.fst d a ≫ fst F O) =
        lift (pullback.snd π a ≫ b) (pullback.fst π a) ≫ (O ◁ g₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc, baseChangeMap_snd,
          Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc, baseChangeMap_fst,
          Category.assoc]
        dsimp only [g]
        rw [CartesianMonoidalCategory.lift_fst, Category.assoc,
          CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc, CartesianMonoidalCategory.lift_snd]
    rw [hcomp, Category.assoc _ (O ◁ g₀) evalF, hgε]
    rw [← Category.assoc _ l ev]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, baseChangeMap_fst, Category.assoc]
      dsimp only [endpt]
      rw [CartesianMonoidalCategory.lift_fst, Category.comp_id, Category.assoc, pullback.lift_fst,
        CartesianMonoidalCategory.lift_snd]
    · rw [Category.assoc, pullback.lift_snd, hHrestrict, hH₀, Category.assoc, pullback.lift_snd]
      dsimp only [sec]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, pullback.condition]
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_snd]
  let : InnerFibration (Over.mk q).hom := inferInstanceAs (InnerFibration q)
  let : F.Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  let : D.Quasicategory := quasicategory_of_innerFibration d
  refine ⟨φ, hφ, hφε, (categoricalEquivalences_iff_exists_inverse φ).2 ⟨g, ?_, ?_⟩⟩
  · rw [hφg]
  · exact functionSpaceIsoClass_eq_of_coherentCylinder η hη₀ hη₁

end
end HigherAlgebra.Module

namespace HigherAlgebra.Module

noncomputable section

variable {O C K P : SSet.{u}} {a b : K ⟶ O} {q : C ⟶ O} {π : P ⟶ O}
  {r : O ⟶ FinitePointed.nerve.{u}} {ev : pullback π a ⟶ C}
  {hev : ev ≫ q = pullback.snd π a ≫ b}

/-- Base changing the paired endpoint map along the chosen first coordinate gives the comparison
over any simplicial parameter. -/
private theorem trivialKanFibrations_pullbackEndpoints (hp : trivialKanFibrations (lift a b))
    {Y : SSet.{u}} (f : Y ⟶ O) :
    trivialKanFibrations (lift (pullback.fst f a) (pullback.snd f a ≫ b)) := by
  let g := lift (fst Y O ≫ f) (snd Y O)
  let h := lift (pullback.fst f a) (pullback.snd f a ≫ b)
  have sq : IsPullback (pullback.snd f a) h (lift a b) g := by
    apply IsPullback.mk'
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [g, h]
        rw [Category.assoc (lift (pullback.fst f a) (pullback.snd f a ≫ b)),
          CartesianMonoidalCategory.lift_fst, ← Category.assoc,
          CartesianMonoidalCategory.lift_fst, pullback.condition,
          Category.assoc (pullback.snd f a), CartesianMonoidalCategory.lift_fst]
      · simp only [g, h, Category.assoc, CartesianMonoidalCategory.lift_snd]
    · intro Z u v hs hh
      apply pullback.hom_ext
      · have he := congrArg (· ≫ fst Y O) hh
        simpa only [Category.assoc, h, CartesianMonoidalCategory.lift_fst] using he
      · exact hs
    · intro Z u v hw
      have ha := congrArg (· ≫ fst O O) hw
      have hb := congrArg (· ≫ snd O O) hw
      simp only [g, Category.assoc, CartesianMonoidalCategory.lift_fst] at ha
      simp only [g, Category.assoc, CartesianMonoidalCategory.lift_snd] at hb
      refine ⟨pullback.lift (v ≫ fst Y O) u (by rw [Category.assoc, ← ha]), pullback.lift_snd _ _ _, ?_⟩
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [h]
        rw [Category.assoc, CartesianMonoidalCategory.lift_fst, pullback.lift_fst]
      · dsimp only [h]
        rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
          pullback.lift_snd, hb]
  exact trivialKanFibrations.of_isPullback sq hp

private theorem trivialKanFibrations_fiberTarget (hp : trivialKanFibrations (lift a b))
    (f : (Δ[0] : SSet.{u}) ⟶ O) : trivialKanFibrations (pullback.snd f a ≫ b) := by
  let T : SSet.{u} := Δ[0]
  let s := snd T O
  let i := lift (stdSimplex.isTerminalObj₀.from O) (𝟙 O)
  have hi : s ≫ i = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, Category.id_comp]
  let : IsIso s := ⟨i, hi, CartesianMonoidalCategory.lift_snd _ _⟩
  rw [← CartesianMonoidalCategory.lift_snd (pullback.fst f a) (pullback.snd f a ≫ b)]
  exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_pullbackEndpoints hp f)
    (trivialKanFibrations.of_isIso s)

private theorem preservesInert_iff_of_fiberEvaluation [O.Quasicategory]
    (hp : trivialKanFibrations (lift a b)) (v : P _⦋0⦌) (F : O ⟶ C) (hF : F ≫ q = 𝟙 O)
    (w : (Δ[0] : SSet.{u}) ⟶ P) (hw : w = SSet.yonedaEquiv.symm v)
    (hEval : baseChangeMap (r := w) (q := π) rfl a ≫ ev = pullback.snd (w ≫ π) a ≫ b ≫ F) :
    FiberPreservesInert r q K a b P π ev v ↔ IsOperadMap r (q ≫ r) F := by
  subst w
  let w := SSet.yonedaEquiv.symm v
  let f := w ≫ π
  let t := pullback.snd f a ≫ b
  change (∀ e : (Δ[1] : SSet.{u}) ⟶ pullback f a,
    IsInertEdge r (e ≫ pullback.snd f a ≫ a) → IsInertEdge r (e ≫ t) →
      IsInertEdge (q ≫ r) (e ≫ baseChangeMap (r := w) (q := π) rfl a ≫ ev)) ↔ _
  have he₀ (e : (Δ[1] : SSet.{u}) ⟶ pullback f a) : IsInertEdge r (e ≫ pullback.snd f a ≫ a) := by
    rw [← pullback.condition]
    have hf : f = SSet.const (SSet.yonedaEquiv f) := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    rw [show e ≫ pullback.fst f a ≫ f = SSet.const (SSet.yonedaEquiv f) from
      (Category.assoc e (pullback.fst f a) f).symm.trans
        ((congrArg ((e ≫ pullback.fst f a) ≫ ·) hf).trans (SSet.comp_const _ _))]
    exact isInertEdge_const r _
  constructor
  · intro h
    refine ⟨by rw [← Category.assoc, hF, Category.id_comp], fun e he ↦ ?_⟩
    obtain ⟨s, hs⟩ := HigherToposTheory.exists_section_of_trivialKanFibrations
      (trivialKanFibrations_fiberTarget hp f)
    have he' : (e ≫ s) ≫ t = e := by
      rw [Category.assoc, hs, Category.comp_id]
    have hv := h (e ≫ s) (he₀ _) (by rw [he']; exact he)
    rw [hEval] at hv
    change IsInertEdge (q ≫ r) ((e ≫ s) ≫ t ≫ F) at hv
    rw [← Category.assoc, he'] at hv
    exact hv
  · intro h e _ he
    rw [hEval, ← Category.assoc, ← Category.assoc]
    exact h.2 (e ≫ t) he

set_option maxHeartbeats 600000 in
/-- HA 3.3.3.6–7. The specified comparison on operadic algebras is the restriction of the equivalence
on all diagrams along the full subcategories given by the inert test. -/
theorem categoricalEquivalences_nullArrowAlgebraComparison
    [O.Quasicategory] [C.Quasicategory] [P.Quasicategory] [InnerFibration q]
    (hp : trivialKanFibrations (lift a b)) (ha : categoricalFibrations a)
    (hP : IsPushforward K a b q P π ev hev) :
    let F := overMappingSpace (Over.mk (𝟙 O)) (Over.mk q)
    let Q : ObjectProperty F.HomotopyCategory :=
      fun v ↦ IsOperadMap r (q ≫ r) (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q)
        (HomotopyCategory.objEquiv v)).left
    let Alg := fullSubcategory F Q
    let evAlg := (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) (Alg : SSet.{u}) Alg.ι).val
    let PInert : ObjectProperty P.HomotopyCategory :=
      fun v ↦ FiberPreservesInert r q K a b P π ev (HomotopyCategory.objEquiv v)
    let pAlg := fullSubcategory P PInert
    ∀ (φAlg : (Alg : SSet.{u}) ⊗ O ⟶ (pAlg : SSet.{u}))
      (hφπ : φAlg ≫ pAlg.ι ≫ π = snd (Alg : SSet.{u}) O),
      pullback.map (snd (Alg : SSet.{u}) O) a π a (φAlg ≫ pAlg.ι) (𝟙 K) (𝟙 O)
          (by rw [Category.assoc, hφπ, Category.comp_id]) (by rw [Category.id_comp, Category.comp_id]) ≫ ev =
        lift (pullback.snd _ _ ≫ b) (pullback.fst _ _ ≫ fst (Alg : SSet.{u}) O) ≫ evAlg →
      categoricalEquivalences φAlg := by
  intro F Q Alg evAlg PInert pAlg φAlg hφπ hφeval
  obtain ⟨φ, hφ, hφε, hφe⟩ := exists_categoricalEquivalences_nullArrowPushforward hp hP
  let D := F ⊗ O
  let d := snd F O
  let evalF := (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) F (𝟙 F)).val
  have hEval : baseChangeMap hφ a ≫ ev =
      lift (pullback.snd d a ≫ b) (pullback.fst d a ≫ fst F O) ≫ evalF := hφε
  let Q' := Q.inverseImage (mapHomotopyCategory (fst F O))
  let D₀ := fullSubcategory D Q'
  have hPred (v : D _⦋0⦌) : Q' (HomotopyCategory.mk v) ↔
      PInert (HomotopyCategory.mk (φ.app (op ⦋0⦌) v)) := by
    let w : (Δ[0] : SSet.{u}) ⟶ D := SSet.yonedaEquiv.symm v
    let f := (w ≫ φ) ≫ π
    let vF := (fst F O).app (op ⦋0⦌) v
    let fF := (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q) vF).left
    have hfF : fF ≫ q = 𝟙 O := Over.w (overMappingSpaceVertexEquiv _ _ vF)
    have hwp : w ≫ d = f := by
      dsimp only [f]
      rw [Category.assoc, hφ]
    have hF : (O ◁ (w ≫ fst F O)) ≫ evalF = fst O (Δ[0] : SSet.{u}) ≫ fF := by
      have h := overMappingSpaceHomEquiv_naturality (Over.mk (𝟙 O)) (Over.mk q) (w ≫ fst F O) (𝟙 F)
      rw [Category.comp_id] at h
      refine h.symm.trans ?_
      have hwF : w ≫ fst F O = SSet.yonedaEquiv.symm vF :=
        SSet.yonedaEquiv_symm_comp _ _
      rw [hwF]
      have hx := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
        (Over.mk (𝟙 O)) (Over.mk q) (overMappingSpaceVertexEquiv _ _ vF)
      rwa [Equiv.symm_apply_apply] at hx
    have hV : baseChangeMap (r := w ≫ φ) (q := π) rfl a ≫ ev = pullback.snd f a ≫ b ≫ fF := by
      rw [← changeParameter_comp w φ hwp hφ _ rfl,
        Category.assoc (baseChangeMap hwp a) (baseChangeMap hφ a) ev, hEval,
        ← Category.assoc (baseChangeMap hwp a) _ evalF]
      have hh : baseChangeMap hwp a ≫ lift (pullback.snd d a ≫ b) (pullback.fst d a ≫ fst F O) =
          lift (pullback.snd f a ≫ b) (pullback.fst f a) ≫ (O ◁ (w ≫ fst F O)) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
            baseChangeMap_snd, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
            CartesianMonoidalCategory.lift_fst]
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
            baseChangeMap_fst, Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            ← Category.assoc (lift (pullback.snd f a ≫ b) (pullback.fst f a)) (snd O Δ[0]),
            CartesianMonoidalCategory.lift_snd]
      rw [hh, Category.assoc _ (O ◁ (w ≫ fst F O)) evalF, hF,
        ← Category.assoc (lift (pullback.snd f a ≫ b) (pullback.fst f a)) (fst O Δ[0]),
        CartesianMonoidalCategory.lift_fst]
      exact Category.assoc (pullback.snd f a) b fF
    change IsOperadMap r (q ≫ r) fF ↔ FiberPreservesInert r q K a b P π ev (φ.app _ v)
    exact (preservesInert_iff_of_fiberEvaluation hp _ fF hfF (w ≫ φ)
      (SSet.yonedaEquiv_symm_comp _ _) hV).symm
  have hQeq : D₀ = Alg.preimage (fst F O) := by
    ext n x
    change (∀ v : ⦋0⦌ ⟶ n.unop, Q (HomotopyCategory.mk
      ((fst F O).app _ (D.map v.op x)))) ↔
      ∀ v : ⦋0⦌ ⟶ n.unop, Q (HomotopyCategory.mk (F.map v.op ((fst F O).app _ x)))
    refine forall_congr' fun v ↦ ?_
    exact iff_of_eq (congrArg (fun z ↦ Q (HomotopyCategory.mk z))
      (HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen.sset_nat_apply (fst F O) v.op x))
  let ι : (Alg : SSet.{u}) ⊗ O ⟶ D := Alg.ι ▷ O
  let e : (Alg : SSet.{u}) ⊗ O ≅ (D₀ : SSet.{u}) :=
    (FamilyAlgebraFibrations.isPullback_prod_fst Alg.ι O).isoIsPullback _ _
      (Alg.isPullback_fromPreimage (fst F O)) ≪≫
      Subcomplex.eqToIso hQeq.symm
  have he : e.hom ≫ D₀.ι = ι := by
    dsimp only [e, Iso.trans_hom]
    have eq {U V : D.Subcomplex} (h : U = V) : (Subcomplex.eqToIso h).hom ≫ V.ι = U.ι := by
      subst V
      exact Category.id_comp _
    rw [Category.assoc, eq, IsPullback.isoIsPullback_hom_snd]
  let : InnerFibration (Over.mk q).hom := inferInstanceAs (InnerFibration q)
  let : F.Quasicategory := HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  let : D.Quasicategory := quasicategory_of_innerFibration d
  let : PInert.IsClosedUnderIsomorphisms :=
    isClosedUnderIsomorphisms_fiberPreservesInert (r := r) (q := q) (ev := ev) ha
  have hRange : Subcomplex.range (D₀.ι ≫ φ) ≤ pAlg :=
    HigherToposTheory.range_le_fullSubcategory_of_vertices PInert _ fun v ↦
      (hPred v.val).1 ((mem_fullSubcategory_obj_zero Q' v.val).1 v.property)
  let ψ := Subcomplex.lift _ hRange
  have hψ : categoricalEquivalences ψ :=
    HigherToposTheory.AccessibleLocalization.categoricalEquivalences_fullSubcategory_of_iff Q' PInert
      φ hφe hPred (fun ⟨i⟩ ↦ PInert.prop_iff_of_iso i)
  have hFactor : φAlg ≫ pAlg.ι = ι ≫ φ := by
    let dA := snd (Alg : SSet.{u}) O
    have hιd : ι ≫ d = dA := CartesianMonoidalCategory.whiskerRight_snd _ _
    have w : (ι ≫ φ) ≫ π = dA := by rw [Category.assoc, hφ, hιd]
    have w' : (φAlg ≫ pAlg.ι) ≫ π = dA := (Category.assoc _ _ _).trans hφπ
    apply congrArg Subtype.val ((hP _ dA).injective (a₁ := ⟨φAlg ≫ pAlg.ι, w'⟩)
      (a₂ := ⟨ι ≫ φ, w⟩) (Subtype.ext ?_))
    change baseChangeMap w' a ≫ ev = baseChangeMap w a ≫ ev
    have hL : baseChangeMap w' a ≫ ev =
        lift (pullback.snd dA a ≫ b) (pullback.fst dA a ≫ fst (Alg : SSet.{u}) O) ≫ evAlg := hφeval
    rw [hL, ← changeParameter_comp ι φ hιd hφ _ w, Category.assoc, hEval, ← Category.assoc]
    have hEvalAlg : evAlg = (O ◁ Alg.ι) ≫ evalF := by
      have h := overMappingSpaceHomEquiv_naturality (Over.mk (𝟙 O)) (Over.mk q) Alg.ι (𝟙 F)
      rw [Category.comp_id] at h
      exact h
    rw [hEvalAlg, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst,
        Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc, baseChangeMap_snd]
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.lift_snd]
      rw [← Category.assoc (baseChangeMap hιd a) (pullback.fst d a),
        baseChangeMap_fst, Category.assoc]
      exact (congrArg (pullback.fst dA a ≫ ·) (CartesianMonoidalCategory.whiskerRight_fst Alg.ι O)).symm
  have hRest : φAlg = e.hom ≫ ψ := by
    rw [← cancel_mono pAlg.ι, hFactor, Category.assoc, Subcomplex.lift_ι, ← Category.assoc, he]
  rw [hRest]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hψ

end
end HigherAlgebra.Module
