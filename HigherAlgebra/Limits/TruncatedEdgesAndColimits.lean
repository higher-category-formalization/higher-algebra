module

public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter6.OvercategoryMappingFibers
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.InfinityConnectiveLifting
import HigherToposTheory.Chapter7.ClosedComplementSubtopos
import HigherToposTheory.Chapter7.HeytingVanishing
import LeanFormalizations.Quasicategories.RelativeOvercategoryCommonBase

/-!
# Truncated edges and maps out of colimits

Let `q : x ⟶ y` be an edge of a quasicategory with pullbacks. Composition with `q` maps the
space of maps `V ⟶ x` to the space of maps `V ⟶ y`. If it is an equivalence for all values of a
colimit cocone, then it is one for the cone point. For a truncated edge much less is enough: one
value of the cocone, to which all others map, if the values are again colimits of such cocones
(`isEquivalenceOnMaps_of_colimits`).

The proof is by induction on the truncation degree. The diagonal of `q` is truncated in a smaller
degree. It is an equivalence on the maps out of `V` iff the restriction of cones with source `V`,
from the cospan of `q` with itself to its first leg, is an equivalence. In this case a map
`V ⟶ y` has a contractible space of lifts to `x` as soon as it has one lift.

The same argument lifts a single map: if `q` has empty or contractible spaces of lifts on the
values of the cocone, then a map out of the cone point lifts to `x` if its restriction to the
chosen value lifts (`exists_comp_eq_of_coneValue`).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet HomotopicalAlgebra
open HigherToposTheory hiding simplicialJoin simplicialJoinBifunctor simplicialJoinInl
  simplicialJoinInl_naturality simplicialJoinInr simplicialJoinInr_naturality simplicialJoinStdIso
  simplicialJoinStdIso_inl simplicialJoinStdIso_inr simplicialJoinStdIso_naturality
  rightMappingSpace rightMappingSpace_kanComplex
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse coneFiberRestrictTo
  coneFiberRestrictTo_fst coneFiberRestrictTo_snd cospanConeTriangle
  exists_edge_of_homotopyCategory_hom fibration_of_rightFibrations_of_kanComplex
  isIso_toKanHomotopyCategory_map_iff_of_kan isPullback_coneFiberRestrictTo_of_isPushout
  isPushout_cospanCone kanComplex_standardPoint kanFibration_pullback_snd leftAnodyneExtensions
  leftAnodyneExtensions_initialEndpoint leftAnodyneExtensions_simplicialJoinInl_point
  leftFibrations leftJoinExtensionsProjection leftJoinExtensionsRestrict
  leftJoinExtensionsRestrictTo leftJoinExtensionsRestrictTo_comp
  leftJoinExtensionsRestrictTo_projection rightAnodyneExtensions_simplicialJoinInr_point
  rightFibrations rightFibrations_leftJoinExtensionsProjection
  rightFibrations_leftJoinExtensionsRestrict_of_mono
  rightFibrations_rightMappingSpaceOverEdgeToTarget rightMappingSpace rightMappingSpaceOverEdge
  rightMappingSpaceOverEdgeSection rightMappingSpaceOverEdgeSection_comp
  rightMappingSpaceOverEdgeToSource rightMappingSpaceOverEdgeToTarget
  rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo rightMappingSpaceVertexEquiv
  rightMappingSpace_kanComplex rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne
  rlp_monomorphisms_of_fibration_of_homotopyInverse
  rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers
  rlp_rightMappingSpaceOverEdgeToSource simplicialJoin simplicialJoinBifunctor simplicialJoinInl
  simplicialJoinInl_naturality simplicialJoinInr simplicialJoinInr_naturality simplicialJoinStdIso
  simplicialJoinStdIso_inl simplicialJoinStdIso_inr simplicialJoinStdIso_naturality
  toKanHomotopyCategory)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Limits

noncomputable section

variable {X : SSet.{u}}

/-- A map which Kan replacement sends to an isomorphism of the homotopy category of spaces. -/
private abbrev IsWeq {A B : SSet.{u}} (f : A ⟶ B) : Prop := IsIso (toKanHomotopyCategory.map f)

private theorem isWeq_of_rlp {A B : SSet.{u}} {f : A ⟶ B} (h : (monomorphisms SSet.{u}).rlp f) :
    IsWeq f :=
  isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (by rwa [trivialKanFibrations_eq_rlp_monomorphisms]))

private theorem leftJoinExtensionsRestrictTo_comp' {A B D : SSet.{u}} (i : A ⟶ B) (j : B ⟶ D)
    {a : A ⟶ X} {b : B ⟶ X} {d : D ⟶ X} (hi : i ≫ b = a) (hj : j ≫ d = b)
    (h : (i ≫ j) ≫ d = a) :
    leftJoinExtensionsRestrictTo (i ≫ j) h =
      leftJoinExtensionsRestrictTo j hj ≫ leftJoinExtensionsRestrictTo i hi :=
  (leftJoinExtensionsRestrictTo_comp ..).symm

private theorem coneFiberRestrictTo_comp {A B D : SSet.{u}} (i : A ⟶ B) (j : B ⟶ D)
    {a : A ⟶ X} {b : B ⟶ X} {d : D ⟶ X} (hi : i ≫ b = a) (hj : j ≫ d = b)
    (h : (i ≫ j) ≫ d = a) (V : X _⦋0⦌) :
    coneFiberRestrictTo (i ≫ j) h V = coneFiberRestrictTo j hj V ≫ coneFiberRestrictTo i hi V := by
  apply pullback.hom_ext
  · rw [Category.assoc, coneFiberRestrictTo_fst, coneFiberRestrictTo_fst, ← Category.assoc,
      coneFiberRestrictTo_fst, Category.assoc, leftJoinExtensionsRestrictTo_comp' i j hi hj h]
  · rw [Category.assoc, coneFiberRestrictTo_snd, coneFiberRestrictTo_snd, coneFiberRestrictTo_snd]

private theorem isPullback_coneFiberRestrictTo {A B : SSet.{u}} (i : A ⟶ B)
    {a : A ⟶ X} {b : B ⟶ X} (h : i ≫ b = a) (V : X _⦋0⦌) :
    IsPullback (pullback.fst (leftJoinExtensionsProjection b) (SSet.const V : Δ[0] ⟶ X))
      (coneFiberRestrictTo i h V) (leftJoinExtensionsRestrictTo i h)
      (pullback.fst (leftJoinExtensionsProjection a) (SSet.const V)) := by
  refine IsPullback.of_bot ?_ (coneFiberRestrictTo_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
  rw [coneFiberRestrictTo_snd,
    leftJoinExtensionsRestrictTo_projection]
  exact IsPullback.of_hasPullback _ _

private theorem isWeq_coneFiberRestrictTo_of_rlp {A B : SSet.{u}} (i : A ⟶ B)
    {a : A ⟶ X} {b : B ⟶ X} (h : i ≫ b = a) (V : X _⦋0⦌)
    (hi : (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRestrict i b)) :
    IsWeq (coneFiberRestrictTo i h V) := by
  subst h
  refine isWeq_of_rlp ((monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_coneFiberRestrictTo i rfl V) ?_)
  simpa [leftJoinExtensionsRestrictTo] using hi

private theorem isWeq_coneFiberRestrictTo_of_leftAnodyne [X.Quasicategory] {A B : SSet.{u}}
    (i : A ⟶ B)
    (hi : leftAnodyneExtensions i) {a : A ⟶ X} {b : B ⟶ X} (h : i ≫ b = a) (V : X _⦋0⦌) :
    IsWeq (coneFiberRestrictTo i h V) :=
  isWeq_coneFiberRestrictTo_of_rlp i h V
    (rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne
      i hi b)

private theorem coneFiberRestrictTo_congr {A B : SSet.{u}} {i j : A ⟶ B} (e : i = j)
    {a : A ⟶ X} {b : B ⟶ X} (h : i ≫ b = a) (h' : j ≫ b = a) (V : X _⦋0⦌) :
    coneFiberRestrictTo i h V = coneFiberRestrictTo j h' V := by
  subst e; rfl

/-- Two out of three for restrictions of cone fibres. -/
private theorem isWeq_restrict_comp_iff_left {A B D : SSet.{u}} (i : A ⟶ B) (j : B ⟶ D) {k : A ⟶ D}
    (hk : i ≫ j = k)
    {a : A ⟶ X} {b : B ⟶ X} {d : D ⟶ X} (hi : i ≫ b = a) (hj : j ≫ d = b)
    (h : k ≫ d = a) (V : X _⦋0⦌) (hw : IsWeq (coneFiberRestrictTo j hj V)) :
    IsWeq (coneFiberRestrictTo k h V) ↔ IsWeq (coneFiberRestrictTo i hi V) := by
  subst hk
  rw [IsWeq, coneFiberRestrictTo_comp i j hi hj h V, Functor.map_comp]
  exact isIso_comp_left_iff _ _

private theorem isWeq_restrict_comp_iff_right {A B D : SSet.{u}} (i : A ⟶ B) (j : B ⟶ D) {k : A ⟶ D}
    (hk : i ≫ j = k)
    {a : A ⟶ X} {b : B ⟶ X} {d : D ⟶ X} (hi : i ≫ b = a) (hj : j ≫ d = b)
    (h : k ≫ d = a) (V : X _⦋0⦌) (hw : IsWeq (coneFiberRestrictTo i hi V)) :
    IsWeq (coneFiberRestrictTo k h V) ↔ IsWeq (coneFiberRestrictTo j hj V) := by
  subst hk
  rw [IsWeq, coneFiberRestrictTo_comp i j hi hj h V, Functor.map_comp]
  exact isIso_comp_right_iff _ _

/-- The edge `f` is local for `V`. -/
private def LocMap (V : X _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  IsWeq (coneFiberRestrictTo (stdSimplex.δ (0 : Fin 2)) (rfl : _ ≫ f = _) V)

private theorem locMap_iff {V : X _⦋0⦌} {f : (Δ[1] : SSet.{u}) ⟶ X} {r : (Δ[0] : SSet.{u}) ⟶ X}
    (h : stdSimplex.δ (0 : Fin 2) ≫ f = r) :
    LocMap V f ↔ IsWeq (coneFiberRestrictTo (stdSimplex.δ (0 : Fin 2)) h V) := by
  subst h; rfl

private theorem δ_comp_δ_std {n : ℕ} {i j : Fin (n + 2)} (H : i ≤ j) :
    (stdSimplex.δ i : (Δ[n] : SSet.{u}) ⟶ Δ[n + 1]) ≫ stdSimplex.δ j.succ =
      stdSimplex.δ j ≫ stdSimplex.δ i.castSucc :=
  CosimplicialObject.δ_comp_δ _ H

variable [X.Quasicategory]

private theorem isWeq_restrict_δ_one (f : (Δ[1] : SSet.{u}) ⟶ X) {r : (Δ[0] : SSet.{u}) ⟶ X}
    (h : stdSimplex.δ (1 : Fin 2) ≫ f = r) (V : X _⦋0⦌) :
    IsWeq (coneFiberRestrictTo (stdSimplex.δ (1 : Fin 2)) h V) :=
  isWeq_coneFiberRestrictTo_of_leftAnodyne _
    leftAnodyneExtensions_initialEndpoint h V

omit [X.Quasicategory] in
private theorem leftAnodyne_initialVertex :
    leftAnodyneExtensions ((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      stdSimplex.δ (2 : Fin 3)) := by
  have e : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ _) ≫ stdSimplex.δ (2 : Fin 3) =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫
        (simplicialJoinStdIso.{u} 0 1).hom := by
    rw [simplicialJoinStdIso_inl,
      CosimplicialObject.δ, CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]
    congr 1; ext i : 3; fin_cases i; rfl
  rw [e]
  exact leftFibrations.llp.comp_mem _ _
    (leftAnodyneExtensions_simplicialJoinInl_point _)
    (llp_of_isIso _ _)

/-- For a 2-simplex whose long edge is local, the first edge is local iff the last one is. -/
private theorem locMap_iff_of_simplex (s : (Δ[2] : SSet.{u}) ⟶ X) (V : X _⦋0⦌)
    (h₁ : LocMap V (stdSimplex.δ (1 : Fin 3) ≫ s)) :
    LocMap V (stdSimplex.δ (2 : Fin 3) ≫ s) ↔ LocMap V (stdSimplex.δ (0 : Fin 3) ≫ s) := by
  have hv : IsWeq (coneFiberRestrictTo ((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      stdSimplex.δ (2 : Fin 3)) (rfl : _ ≫ s = _) V) :=
    isWeq_coneFiberRestrictTo_of_leftAnodyne _ leftAnodyne_initialVertex rfl V
  have h2 : IsWeq (coneFiberRestrictTo (stdSimplex.δ (2 : Fin 3)) (rfl : _ ≫ s = _) V) :=
    (isWeq_restrict_comp_iff_right (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (2 : Fin 3)) rfl
      (Category.assoc _ _ _).symm rfl rfl V (isWeq_restrict_δ_one _ _ _)).1 hv
  have h1 : IsWeq (coneFiberRestrictTo (stdSimplex.δ (1 : Fin 3)) (rfl : _ ≫ s = _) V) :=
    (isWeq_restrict_comp_iff_right (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (1 : Fin 3))
      (δ_comp_δ_std (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl).symm
      (by rw [← Category.assoc]
          exact congrArg (· ≫ s) (δ_comp_δ_std (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl).symm)
      rfl rfl V (isWeq_restrict_δ_one _ _ _)).1 hv
  -- The last vertex.
  have e02 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ _) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
    δ_comp_δ_std (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl
  have e12 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ _) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
    δ_comp_δ_std (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  have l0 : IsWeq (coneFiberRestrictTo ((stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      stdSimplex.δ (0 : Fin 3)) (rfl : _ ≫ s = _) V) :=
    (isWeq_restrict_comp_iff_left (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 3))
      e02 (by rw [← Category.assoc, e02]) rfl rfl V h1).2 ((locMap_iff _).1 h₁)
  have a1 : LocMap V (stdSimplex.δ (0 : Fin 3) ≫ s) ↔
      IsWeq (coneFiberRestrictTo (stdSimplex.δ (0 : Fin 3)) (rfl : _ ≫ s = _) V) := by
    constructor
    · intro h
      exact (isWeq_restrict_comp_iff_right (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (0 : Fin 3))
        rfl (Category.assoc _ _ _).symm rfl rfl V ((locMap_iff _).1 h)).1 l0
    · intro h
      exact (locMap_iff _).2 ((isWeq_restrict_comp_iff_left (stdSimplex.δ (0 : Fin 2))
        (stdSimplex.δ (0 : Fin 3)) rfl (Category.assoc _ _ _).symm rfl rfl V h).1 l0)
  rw [a1, locMap_iff (r := (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)) ≫ s)
    (by rw [← Category.assoc, e12]),
    ← isWeq_restrict_comp_iff_left (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (2 : Fin 3))
      e12 _ rfl rfl V h2]
  exact isWeq_restrict_comp_iff_right (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (0 : Fin 3)) rfl
    (Category.assoc _ _ _).symm rfl rfl V (isWeq_restrict_δ_one _ _ _)

omit [X.Quasicategory] in
private theorem isWeq_restrict_of_isLimitDiagram {K : SSet.{u}}
    (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) (hc : IsLimitDiagram c) (V : X _⦋0⦌) :
    IsWeq (coneFiberRestrictTo (simplicialJoinInr (Δ[0] : SSet.{u}) K) (rfl : _ ≫ c = _) V) := by
  apply isWeq_coneFiberRestrictTo_of_rlp
  have h := (Chapter5.ArrowLimits.isLimitDiagram_iff_trivialKanFibrations_restrict c).1 hc
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (Arrow.isoMk (simplicialOvercategoryIsoShared c)
      (simplicialOvercategoryIsoShared (simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c))
      (simplicialOvercategoryRestrict_isoShared
        (simplicialJoinInr (Δ[0] : SSet.{u}) K) c).symm)).1 h

omit [X.Quasicategory] in
private theorem cospanConeTriangle_eq (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) :
    cospanConeTriangle leg =
      (simplicialJoinStdIso.{u} 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ leg) :=
  rfl

omit [X.Quasicategory] in
private theorem cospanLeg_comp_inr (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) :
    leg ≫ simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] =
      stdSimplex.δ (0 : Fin 3) ≫ cospanConeTriangle leg := by
  rw [cospanConeTriangle_eq]
  rw [← Category.assoc]
  have h0 : stdSimplex.δ (0 : Fin 3) ≫
      (simplicialJoinStdIso.{u} 0 1).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
    apply (cancel_mono (simplicialJoinStdIso.{u} 0 1).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      simplicialJoinStdIso_inr, CosimplicialObject.δ]
    congr 1; ext i : 3; fin_cases i <;> rfl
  rw [h0]
  exact (simplicialJoinInr_naturality (𝟙 Δ[0]) leg).symm

omit [X.Quasicategory] in
private theorem cospanInl_eq (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) :
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
        cospanConeTriangle leg =
      simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] := by
  rw [cospanConeTriangle_eq]
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
      (simplicialJoinStdIso.{u} 0 1).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] := by
    apply (cancel_mono (simplicialJoinStdIso.{u} 0 1).hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      simplicialJoinStdIso_inl,
      CosimplicialObject.δ, CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]
    congr 1; ext i : 3; fin_cases i; rfl
  rw [← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ (1 : Fin 2)), h0]
  exact (simplicialJoinInl_naturality (𝟙 Δ[0])
    leg).trans (Category.id_comp _)

/-- The first edge of a limit cone over a cospan. -/
private abbrev coneLeg (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) :
    (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] :=
  stdSimplex.δ (2 : Fin 3) ≫ cospanConeTriangle leg

/-- A leg of a limit cone on a cospan is local iff the restriction of cones to the
edge of the cospan is an equivalence. -/
private theorem locMap_coneLeg_iff (c : simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] ⟶ X)
    (hc : IsLimitDiagram c) (V : X _⦋0⦌) (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2])
    {q : (Λ[2, 2] : SSet.{u}) ⟶ X} (hq : simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ c = q) :
    LocMap V (coneLeg leg ≫ c) ↔ IsWeq (coneFiberRestrictTo leg (rfl : _ ≫ q = _) V) := by
  subst hq
  let D := simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2]
  have hR := isWeq_restrict_of_isLimitDiagram c hc V
  have hL : IsWeq (coneFiberRestrictTo (simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2])
      (rfl : _ ≫ c = _) V) :=
    isWeq_coneFiberRestrictTo_of_leftAnodyne _
      (leftAnodyneExtensions_simplicialJoinInl_point _) rfl V
  have hP : IsWeq (coneFiberRestrictTo (coneLeg leg) (rfl : _ ≫ c = _) V) :=
    (isWeq_restrict_comp_iff_right (stdSimplex.δ (1 : Fin 2)) (coneLeg leg) (cospanInl_eq leg)
      (by rw [← Category.assoc, cospanInl_eq leg]) rfl rfl V (isWeq_restrict_δ_one _ _ _)).1 hL
  -- The common vertex.
  have ev : stdSimplex.δ (0 : Fin 2) ≫ coneLeg leg =
      (stdSimplex.δ (1 : Fin 2) ≫ leg) ≫ simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] := by
    rw [Category.assoc, cospanLeg_comp_inr, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (δ_comp_δ_std (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))
  let w : (Δ[0] : SSet.{u}) ⟶ D := stdSimplex.δ (0 : Fin 2) ≫ coneLeg leg
  calc LocMap V (coneLeg leg ≫ c)
      ↔ IsWeq (coneFiberRestrictTo w (rfl : w ≫ c = _) V) := by
        rw [locMap_iff (r := w ≫ c) (Category.assoc _ _ _).symm]
        exact (isWeq_restrict_comp_iff_left _ _ rfl _ rfl rfl V hP).symm
    _ ↔ IsWeq (coneFiberRestrictTo (stdSimplex.δ (1 : Fin 2) ≫ leg)
          (show _ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ c = w ≫ c by
            rw [← Category.assoc, ← ev]) V) :=
        isWeq_restrict_comp_iff_left _ _ ev.symm _ rfl rfl V hR
    _ ↔ _ := isWeq_restrict_comp_iff_right _ _ rfl
        (show _ ≫ leg ≫ simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ c = w ≫ c by
            rw [← Category.assoc, ← Category.assoc, ← ev]) rfl _ V (isWeq_restrict_δ_one _ _ _)

private theorem rightFibrations_coneFiberRestrictTo {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    {a : A ⟶ X} {b : B ⟶ X} (h : i ≫ b = a) (V : X _⦋0⦌) :
    rightFibrations (coneFiberRestrictTo i h V) := by
  subst h
  refine rightFibrations.of_isPullback
    (isPullback_coneFiberRestrictTo i rfl V) ?_
  simpa [leftJoinExtensionsRestrictTo] using
    rightFibrations_leftJoinExtensionsRestrict_of_mono i b

/-- The space of cones on `b` with source `V`. -/
private abbrev ConeFiber {B : SSet.{u}} (b : B ⟶ X) (V : X _⦋0⦌) : SSet.{u} :=
  pullback (leftJoinExtensionsProjection b) (SSet.const V : (Δ[0] : SSet.{u}) ⟶ X)

private theorem kanComplex_coneFiber {B : SSet.{u}} (b : B ⟶ X) (V : X _⦋0⦌) :
    (ConeFiber b V).KanComplex := by
  have : (Δ[0] : SSet.{u}).KanComplex :=
    kanComplex_standardPoint
  have : Fibration (pullback.snd (leftJoinExtensionsProjection b) (SSet.const V : Δ[0] ⟶ X)) :=
    fibration_of_rightFibrations_of_kanComplex _
      (rightFibrations.pullback_snd _ _
        (rightFibrations_leftJoinExtensionsProjection b))
  exact isFibrant_of_fibration (pullback.snd (leftJoinExtensionsProjection b) _)

private theorem rlp_of_isWeq {A B : SSet.{u}} [B.KanComplex] {f : A ⟶ B}
    (hf : rightFibrations f) (h : IsWeq f) :
    (monomorphisms SSet.{u}).rlp f := by
  have hF : Fibration f :=
    fibration_of_rightFibrations_of_kanComplex _ hf
  have : A.KanComplex := isFibrant_of_fibration f
  obtain ⟨u, ⟨H⟩, ⟨K⟩⟩ :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan f).1 h
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse f u H K

private theorem isWeaklyContractible_of_rlp {A : SSet.{u}} (f : A ⟶ Δ[0])
    (h : (monomorphisms SSet.{u}).rlp f) : IsWeaklyContractible A := by
  rw [isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map,
    stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from A) f]
  exact isWeq_of_rlp h

omit [X.Quasicategory] in
private theorem isWeq_restrict_congr {A B : SSet.{u}} (i : A ⟶ B) {a a' : A ⟶ X} {b : B ⟶ X}
    (h : i ≫ b = a) (h' : i ≫ b = a') (V : X _⦋0⦌) :
    IsWeq (coneFiberRestrictTo i h V) ↔ IsWeq (coneFiberRestrictTo i h' V) := by
  subst h; subst h'; rfl

omit [X.Quasicategory] in
/-- Two legs of a cospan: restricting cones on the cospan of `q` to the first leg. -/
private theorem isPullback_cospanDiag {x y : X _⦋0⦌} (q : Edge x y) (V : X _⦋0⦌)
    {r : (Δ[0] : SSet.{u}) ⟶ X}
    (h : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm q.edge = r) :
    IsPullback (coneFiberRestrictTo horn₂₂.ι₀₂ (horn₂₂_ι₀₂_comp_cospanDiag q) V)
      (coneFiberRestrictTo horn₂₂.ι₁₂ (horn₂₂_ι₁₂_comp_cospanDiag q) V)
      (coneFiberRestrictTo (stdSimplex.δ (0 : Fin 2)) h V)
      (coneFiberRestrictTo (stdSimplex.δ (0 : Fin 2)) h V) :=
  isPullback_coneFiberRestrictTo_of_isPushout
    horn₂₂.isPushout _ _ _ _ V

/-- If `q` is local, then restriction of cones from the cospan to its first leg
is an equivalence. -/
private theorem isWeq_cospanDiag_of_locMap {x y : X _⦋0⦌} (q : Edge x y) (V : X _⦋0⦌)
    (h : LocMap V (SSet.yonedaEquiv.symm q.edge)) :
    IsWeq (coneFiberRestrictTo horn₂₂.ι₀₂ (rfl : _ ≫ cospanDiag q = _) V) := by
  have := kanComplex_coneFiber (SSet.yonedaEquiv.symm y : (Δ[0] : SSet.{u}) ⟶ X) V
  have h' := rlp_of_isWeq (rightFibrations_coneFiberRestrictTo _ q.δ_zero_yonedaEquiv_symm V)
    ((locMap_iff q.δ_zero_yonedaEquiv_symm).1 h)
  exact (isWeq_restrict_congr _ _ _ V).1 (isWeq_of_rlp
    ((monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_cospanDiag q V _).flip h'))

omit [X.Quasicategory] in
private theorem exists_edge_eq_vertex {y : X _⦋0⦌}
    (t : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌) :
    ∃ k : Edge ((simplicialOvercategoryProjection _).app (op ⦋0⦌) t) y,
      overcategoryVertex k = t := by
  refine ⟨overVertexEdgeStruct y t, ?_⟩
  apply (simplicialOvercategoryVertexEquiv (SSet.const (X := Δ[0]) y)).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex]
  rw [show (overVertexEdgeStruct y t).edge = SSet.yonedaEquiv (overVertexEdge y t) from rfl,
    Equiv.symm_apply_apply, overVertexEdge]
  exact Iso.hom_inv_id_assoc _ _

/-- The mapping space in the slice is a fibre of the restriction of cones to the target. -/
private theorem exists_slice_fiber {V x y : X _⦋0⦌} (q : Edge x y) (k : Edge V y) :
    ∃ φ : rightMappingSpace (overcategoryVertex k) (overcategoryVertex q) ⟶
        pullback (rightMappingSpaceOverEdgeToTarget V q)
          (SSet.const ((rightMappingSpaceVertexEquiv V y).symm k) :
            (Δ[0] : SSet.{u}) ⟶ rightMappingSpace V y),
      HasSimplicialHomotopyInverse φ := by
  have := rightMappingSpace_kanComplex V x
  have := rightMappingSpace_kanComplex V y
  have hf : Fibration (rightMappingSpaceOverEdgeToTarget V q) :=
    fibration_of_rightFibrations_of_kanComplex _
      (rightFibrations_rightMappingSpaceOverEdgeToTarget V q)
  have : (rightMappingSpaceOverEdge V q).KanComplex :=
    isFibrant_of_fibration (rightMappingSpaceOverEdgeToTarget V q)
  let R : KanFibrationReplacement (edgePostcompose V q) :=
    { obj := rightMappingSpaceOverEdge V q
      i := rightMappingSpaceOverEdgeSection V q
      p := rightMappingSpaceOverEdgeToTarget V q
      fac := rfl
      fibration := hf
      hasSimplicialHomotopyInverse := by
        apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
        have h := isWeq_of_rlp
          (rlp_rightMappingSpaceOverEdgeToSource V q)
        have e := congrArg toKanHomotopyCategory.map
          (rightMappingSpaceOverEdgeSection_comp V q)
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at e
        exact (isIso_comp_right_iff _ (toKanHomotopyCategory.map
          (rightMappingSpaceOverEdgeToSource V q))).1 (e ▸ inferInstance) }
  obtain ⟨φ, hφ, -⟩ := exists_sliceMappingSpace_equivalence_fiber (v := overcategoryVertex k)
    rfl q R
  exact ⟨φ, hφ⟩

/-- The mapping space in the slice over `y` from `k` to `q` is contractible iff the
fibre over `k` of the restriction of cones to the target is contractible. -/
private theorem isWeaklyContractible_slice_iff {V x y : X _⦋0⦌} (q : Edge x y) (k : Edge V y) :
    IsWeaklyContractible (rightMappingSpace (overcategoryVertex k) (overcategoryVertex q)) ↔
      IsWeaklyContractible (pullback (rightMappingSpaceOverEdgeToTarget V q)
        (SSet.const ((rightMappingSpaceVertexEquiv V y).symm k) :
          (Δ[0] : SSet.{u}) ⟶ rightMappingSpace V y)) := by
  obtain ⟨φ, hφ⟩ := exists_slice_fiber q k
  exact isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_homotopyInverse hφ)

omit [X.Quasicategory] in
private theorem locMap_iff_target {x y : X _⦋0⦌} (q : Edge x y) (V : X _⦋0⦌) :
    LocMap V (SSet.yonedaEquiv.symm q.edge) ↔ IsWeq (rightMappingSpaceOverEdgeToTarget V q) := by
  rw [rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo]
  exact locMap_iff _

/-- An edge is local for `V` iff all mapping spaces into it in the slice, from objects with
source `V`, are contractible. -/
private theorem locMap_iff_slice {x y : X _⦋0⦌} (q : Edge x y) (V : X _⦋0⦌) :
    LocMap V (SSet.yonedaEquiv.symm q.edge) ↔
      ∀ k : Edge V y, IsWeaklyContractible
        (rightMappingSpace (overcategoryVertex k) (overcategoryVertex q)) := by
  have hr := rightFibrations_rightMappingSpaceOverEdgeToTarget
    V q
  have := rightMappingSpace_kanComplex V y
  have hF : Fibration (rightMappingSpaceOverEdgeToTarget V q) :=
    fibration_of_rightFibrations_of_kanComplex _ hr
  rw [locMap_iff_target]
  constructor
  · intro h k
    rw [isWeaklyContractible_slice_iff]
    exact isWeaklyContractible_of_rlp (pullback.snd _ _)
      ((monomorphisms SSet.{u}).rlp.pullback_snd _ _ (rlp_of_isWeq hr h))
  · intro h
    apply isWeq_of_rlp
    refine rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers
      _ hr fun t ↦ ?_
    obtain ⟨k, hk⟩ := (rightMappingSpaceVertexEquiv V y).symm.surjective (SSet.yonedaEquiv t)
    have ht : t = SSet.const ((rightMappingSpaceVertexEquiv V y).symm k) := by
      rw [hk, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    subst ht
    have hc := (isWeaklyContractible_slice_iff q k).1 (h k)
    have : (Δ[0] : SSet.{u}).KanComplex :=
      kanComplex_standardPoint
    have : Fibration (pullback.snd (rightMappingSpaceOverEdgeToTarget V q)
        (SSet.const ((rightMappingSpaceVertexEquiv V y).symm k) :
          (Δ[0] : SSet.{u}) ⟶ rightMappingSpace V y)) :=
      kanFibration_pullback_snd _ _
    have hK : (pullback (rightMappingSpaceOverEdgeToTarget V q)
        (SSet.const ((rightMappingSpaceVertexEquiv V y).symm k) :
          (Δ[0] : SSet.{u}) ⟶ rightMappingSpace V y)).KanComplex :=
      isFibrant_of_fibration (pullback.snd (rightMappingSpaceOverEdgeToTarget V q) _)
    have h₁ := (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1 hc
    have h₂ := rlp_of_isWeq (rightFibrations.pullback_snd
      (rightMappingSpaceOverEdgeToTarget V q)
      (SSet.const ((rightMappingSpaceVertexEquiv V y).symm k)) hr)
      (stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) _ ▸ h₁)
    have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    rw [terminalIsTerminal.hom_ext
      (terminal.from (pullback (rightMappingSpaceOverEdgeToTarget V q) _))
      (pullback.snd _ _ ≫ terminal.from _)]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ h₂ (rlp_of_isIso _ _)

/-- If restriction of cones from the cospan of `q` with itself to its first leg is an
equivalence, then a nonempty mapping space into `q` in the slice, from an object with
source `V`, is contractible. -/
private theorem isWeaklyContractible_slice_of_vertex {V x y : X _⦋0⦌} (q : Edge x y) (k : Edge V y)
    (h : IsWeq (coneFiberRestrictTo horn₂₂.ι₀₂ (rfl : _ ≫ cospanDiag q = _) V))
    (w : (rightMappingSpace (overcategoryVertex k) (overcategoryVertex q)) _⦋0⦌) :
    IsWeaklyContractible (rightMappingSpace (overcategoryVertex k) (overcategoryVertex q)) := by
  obtain ⟨φ, -⟩ := exists_slice_fiber q k
  rw [isWeaklyContractible_slice_iff]
  let ρ := rightMappingSpaceOverEdgeToTarget V q
  let s : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace V y :=
    SSet.const ((rightMappingSpaceVertexEquiv V y).symm k)
  let t : (Δ[0] : SSet.{u}) ⟶ rightMappingSpaceOverEdge V q :=
    SSet.const w ≫ φ ≫ pullback.fst ρ s
  have ht : t ≫ ρ = s := by
    have e : pullback.fst ρ s ≫ ρ = pullback.snd ρ s ≫ s := pullback.condition
    change (SSet.const w ≫ φ ≫ pullback.fst ρ s) ≫ ρ = s
    rw [Category.assoc, Category.assoc, e, ← Category.assoc, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext ((SSet.const w ≫ φ) ≫ pullback.snd ρ s) (𝟙 _),
      Category.id_comp]
  have hP : IsPullback (coneFiberRestrictTo horn₂₂.ι₀₂ (horn₂₂_ι₀₂_comp_cospanDiag q) V)
      (coneFiberRestrictTo horn₂₂.ι₁₂ (horn₂₂_ι₁₂_comp_cospanDiag q) V) ρ ρ := by
    dsimp only [ρ]
    rw [rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo]
    exact isPullback_cospanDiag q V _
  have := kanComplex_coneFiber (SSet.yonedaEquiv.symm q.edge) V
  have hm : Mono horn₂₂.ι₀₂.{u} := mono_of_mono_fac (horn.ι_ι 2 1 (by simp))
  have h₁ := rlp_of_isWeq (rightFibrations_coneFiberRestrictTo _ (horn₂₂_ι₀₂_comp_cospanDiag q) V)
    ((isWeq_restrict_congr _ _ _ V).1 h)
  have hQ := (IsPullback.of_hasPullback
    (coneFiberRestrictTo horn₂₂.ι₀₂ (horn₂₂_ι₀₂_comp_cospanDiag q) V) t).paste_horiz hP.flip
  have hQ : IsPullback _ _ ρ s := Eq.mp (congrArg (IsPullback _ _ ρ) ht) hQ
  have h₂ := (monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback
    (coneFiberRestrictTo horn₂₂.ι₀₂ (horn₂₂_ι₀₂_comp_cospanDiag q) V) t) h₁
  refine isWeaklyContractible_of_rlp (pullback.snd ρ s) ?_
  have e : pullback.snd ρ s = hQ.isoPullback.inv ≫ pullback.snd _ _ :=
    (hQ.isoPullback_inv_snd).symm
  rw [e]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (rlp_of_isIso _ _) h₂

/-- Being local for the source of an object of the slice. -/
private theorem locMap_iff_slice' {x y : X _⦋0⦌} (q : Edge x y) (V : X _⦋0⦌) :
    LocMap V (SSet.yonedaEquiv.symm q.edge) ↔
      ∀ t : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌,
        (simplicialOvercategoryProjection _).app (op ⦋0⦌) t = V →
          IsWeaklyContractible (rightMappingSpace t (overcategoryVertex q)) := by
  rw [locMap_iff_slice]
  constructor
  · rintro h t rfl
    obtain ⟨k, hk⟩ := exists_edge_eq_vertex t
    exact hk ▸ h k
  · exact fun h k ↦ h _ (simplicialOvercategoryProjection_overcategoryVertex k)

/-- The value of a cocone at a vertex of its shape. -/
abbrev coneValue {K Y : SSet.{u}} (g : simplicialRightCone K ⟶ Y) (k : K _⦋0⦌) : Y _⦋0⦌ :=
  (simplicialRightConeDiagram.app K ≫ g).app (op ⦋0⦌) k

/-- A cocone lifts to the slice over `y` as soon as its cone point is given an edge to `y`. -/
theorem exists_lift_colimitConeApex {K : SSet.{u}} (g : simplicialRightCone K ⟶ X) {y : X _⦋0⦌}
    (t : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌)
    (ht : (simplicialOvercategoryProjection _).app (op ⦋0⦌) t = colimitConeApex g) :
    ∃ G : simplicialRightCone K ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X),
      G ≫ simplicialOvercategoryProjection _ = g ∧ colimitConeApex G = t := by
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)
  have hπ : rightFibrations π :=
    (isRightFibration_iff_rightFibrations π).1 (isRightFibration_simplicialOvercategoryProjection _)
  have sq : CommSq (SSet.const t)
      (simplicialJoinInr K (Δ[0] : SSet.{u})) π g := ⟨by
    apply SSet.yonedaEquiv.injective
    rw [SSet.const_comp, SSet.yonedaEquiv_const, ht]
    rfl⟩
  have := rightAnodyneExtensions_simplicialJoinInr_point K _ hπ
  obtain ⟨⟨l⟩⟩ := this.sq_hasLift sq
  refine ⟨l.l, l.fac_right, ?_⟩
  have e := congrArg SSet.yonedaEquiv l.fac_left
  rw [SSet.yonedaEquiv_const] at e
  exact e

/-- Let `G` be a colimit cocone in the slice over `y`, and `q` an object of the slice. Suppose
that the mapping space from a value of `G` to `q` is contractible once it is nonempty, and that
all values map to one value, which maps to `q`. Then the mapping space from the cone point to `q`
is contractible. -/
theorem isWeaklyContractible_colimitConeApex_of_edge {Y K : SSet.{u}} [Y.Quasicategory]
    (G : simplicialRightCone K ⟶ Y) (hG : IsColimitDiagram G) (q : Y _⦋0⦌) (k₀ : K _⦋0⦌)
    (hk₀ : ∀ k, Nonempty (Edge k k₀)) (h₀ : Nonempty (Edge (coneValue G k₀) q))
    (h : ∀ k, Nonempty (Edge (coneValue G k) q) →
      IsWeaklyContractible (rightMappingSpace (coneValue G k) q)) :
    IsWeaklyContractible (rightMappingSpace (colimitConeApex G) q) := by
  have hs : (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) = SSet.yonedaEquiv (𝟙 _) :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rw [← ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace]
  refine (congrArg (fun s ↦ IsWeaklyContractible
    (LeanFormalizations.Quasicategories.leftMappingSpace
      (G.app (op ⦋0⦌) ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) s)) q)) hs).mp
      (ClosedComplementSubtopos.isWeaklyContractible_leftMappingSpace_of_colimitDiagram
        G hG _ fun k ↦ ?_)
  rw [ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace]
  obtain ⟨w⟩ := h₀
  obtain ⟨e⟩ := hk₀ k
  obtain ⟨m, -⟩ := exists_edge_of_homotopyCategory_hom
    (HomotopyCategory.homMk (e.map (simplicialRightConeDiagram.app K ≫ G)) ≫
      HomotopyCategory.homMk w)
  exact h k ⟨m⟩

/-- Suppose the diagonal of `q` is local for the values of a colimit cocone, and `q` is
local for one value, to which all others map. Then `q` is local for the colimit. -/
private theorem locMap_coneApex {K : SSet.{u}} (g : simplicialRightCone K ⟶ X)
    (hg : IsColimitDiagram g)
    {x y : X _⦋0⦌} (q : Edge x y) (k₀ : K _⦋0⦌) (hk₀ : ∀ k, Nonempty (Edge k k₀))
    (h₀ : LocMap (coneValue g k₀) (SSet.yonedaEquiv.symm q.edge))
    (h : ∀ k, IsWeq (coneFiberRestrictTo horn₂₂.ι₀₂ (rfl : _ ≫ cospanDiag q = _)
      (coneValue g k))) :
    LocMap (colimitConeApex g) (SSet.yonedaEquiv.symm q.edge) := by
  rw [locMap_iff_slice']
  intro t ht
  have : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨G, hGg, rfl⟩ := exists_lift_colimitConeApex g t ht
  have hG : IsColimitDiagram G :=
    isColimitDiagram_of_isColimitDiagram_comp_projection _ G (hGg.symm ▸ hg)
  have hv (k : K _⦋0⦌) : (simplicialOvercategoryProjection _).app (op ⦋0⦌) (coneValue G k) =
      coneValue g k := by
    change (simplicialRightConeDiagram.app K ≫ G ≫ simplicialOvercategoryProjection _).app
      (op ⦋0⦌) k = _
    rw [hGg]
  refine isWeaklyContractible_colimitConeApex_of_edge G hG _ k₀ hk₀ ?_ ?_
  · have := rightMappingSpace_kanComplex (coneValue G k₀)
      (overcategoryVertex q)
    obtain ⟨w⟩ := nonempty_obj0_of_isWeaklyContractible ((locMap_iff_slice' q _).1 h₀ _ (hv k₀))
    exact ⟨rightMappingSpaceVertexEquiv _ _ w⟩
  · rintro k hw
    have hk := h k
    rw [← hv k] at hk
    revert hw
    obtain ⟨f, hf⟩ := exists_edge_eq_vertex (coneValue G k)
    rw [← hf]
    rintro ⟨w'⟩
    exact isWeaklyContractible_slice_of_vertex q f hk ((rightMappingSpaceVertexEquiv _ _).symm w')

section Diagonal

/-- The cone vertex followed by the first corner of the cospan, as an edge of the cone shape. -/
private theorem coneLeg_eq (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) :
    coneLeg leg = (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ leg)) := by
  have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
  rw [CategoryTheory.Functor.map_id] at h
  have e : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) =
      SimplexCategory.δ (2 : Fin 3) := by
    ext i : 3
    fin_cases i <;> rfl
  rw [e] at h
  have h₂ : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 0 1).inv =
      (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact h.symm
  have h₃ : (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ leg)) =
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ (𝟙 _ ×ₘ leg) := by
    rw [prod_comp, Category.comp_id]
  rw [h₃, CategoryTheory.Functor.map_comp, coneLeg, cospanConeTriangle_eq, ← Category.assoc, h₂,
    Category.assoc]

/-- The map from the join that corresponds to a map into the overcategory. -/
private def joinMap {K Y : SSet.{u}} (p : K ⟶ X) (e : Y ⟶ simplicialOvercategory p) :
    simplicialJoin Y K ⟶ X :=
  (simplicialOvercategoryHomEquiv p _ e).val

omit [X.Quasicategory] in
private theorem joinMap_naturality {K Y Z : SSet.{u}} (p : K ⟶ X) (f : Y ⟶ Z)
    (e : Z ⟶ simplicialOvercategory p) :
    joinMap p (f ≫ e) = simplicialJoinBifunctor.map (f ×ₘ 𝟙 K) ≫ joinMap p e :=
  simplicialOvercategoryHomEquiv_naturality p f e

omit [X.Quasicategory] in
private theorem comp_projection {K Y : SSet.{u}} (p : K ⟶ X) (e : Y ⟶ simplicialOvercategory p) :
    e ≫ simplicialOvercategoryProjection p = simplicialJoinInl Y K ≫ joinMap p e :=
  simplicialOvercategoryProjection_homEquiv p e

/-- The triangle of an edge of cones over a diagram and a vertex of the diagram. -/
private def edgeTriangle {K : SSet.{u}} (p : K ⟶ X) (z : (Δ[0] : SSet.{u}) ⟶ K)
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory p) : (Δ[2] : SSet.{u}) ⟶ X :=
  (simplicialJoinStdIso.{u} 1 0).inv ≫ simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ z) ≫
    joinMap p e

omit [X.Quasicategory] in
private theorem δ_two_edgeTriangle {K : SSet.{u}} (p : K ⟶ X) (z : (Δ[0] : SSet.{u}) ⟶ K)
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory p) :
    stdSimplex.δ (2 : Fin 3) ≫ edgeTriangle p z e = e ≫ simplicialOvercategoryProjection p := by
  have h : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
      simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl, CosimplicialObject.δ]
    congr 1; ext i : 3; fin_cases i <;> rfl
  rw [edgeTriangle, ← Category.assoc, h, comp_projection]
  have h' := simplicialJoinInl_naturality (𝟙 (Δ[1] : SSet.{u})) z
  rw [Category.id_comp] at h'
  rw [← Category.assoc, h']

omit [X.Quasicategory] in
private theorem δ_edgeTriangle {K : SSet.{u}} (p : K ⟶ X) (z : (Δ[0] : SSet.{u}) ⟶ K)
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory p) (i : Fin 2)
    (c : (simplicialOvercategory p) _⦋0⦌) (hc : stdSimplex.δ i ≫ e = SSet.const c) :
    stdSimplex.δ i.castSucc ≫ edgeTriangle p z e = (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ z) ≫
        joinMap p (SSet.const c) := by
  have h := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at h
  have e' : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ i.castSucc := by
    ext j : 3
    fin_cases i <;> fin_cases j <;> rfl
  rw [e'] at h
  have h₂ : stdSimplex.δ i.castSucc ≫ (simplicialJoinStdIso.{u} 1 0).inv =
      (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact h.symm
  rw [← hc, joinMap_naturality, edgeTriangle, ← Category.assoc, h₂, Category.assoc]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ joinMap p e) ?_
  refine (CategoryTheory.Functor.map_comp simplicialJoinBifunctor _ _).symm.trans
    (Eq.trans ?_ (CategoryTheory.Functor.map_comp simplicialJoinBifunctor _ _))
  rw [prod_comp, prod_comp, Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]

end Diagonal

/-- A constant edge is local for every object. -/
private theorem locMap_const (V : X _⦋0⦌) (r : (Δ[0] : SSet.{u}) ⟶ X)
    (p : (Δ[1] : SSet.{u}) ⟶ Δ[0]) :
    LocMap V (p ≫ r) := by
  have hi (i : Fin 2) : (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ p = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have h1 : IsWeq (coneFiberRestrictTo (𝟙 (Δ[0] : SSet.{u})) (Category.id_comp r) V) :=
    isWeq_coneFiberRestrictTo_of_leftAnodyne _
      (llp_of_isIso _ _ : leftFibrations.llp _) _ V
  have e (i : Fin 2) : stdSimplex.δ i ≫ p ≫ r = r := by
    rw [← Category.assoc, hi, Category.id_comp]
  have hp := (isWeq_restrict_comp_iff_right (stdSimplex.δ (1 : Fin 2)) p (hi 1) (e 1) rfl
    (Category.id_comp r) V (isWeq_restrict_δ_one _ _ _)).1 h1
  exact (locMap_iff (e 0)).2 ((isWeq_restrict_comp_iff_left (stdSimplex.δ (0 : Fin 2)) p (hi 0)
    (e 0) rfl (Category.id_comp r) V hp).1 h1)

/-- The diagonal of `q` is local for `V` iff the restriction of cones with source `V`, from the
cospan of `q` with itself to its first leg, is an equivalence. -/
private theorem locMap_diagonal_iff {x y : X _⦋0⦌} (q : Edge x y)
    {vQ : (simplicialOvercategory (cospanDiag q)) _⦋0⦌} (hvQ : IsInfinityLimit (cospanDiag q) vQ)
    (e : Edge (selfPullbackVertex q) vQ) (V : X _⦋0⦌) :
    LocMap V (SSet.yonedaEquiv.symm (e.map (simplicialOvercategoryProjection _)).edge) ↔
      IsWeq (coneFiberRestrictTo horn₂₂.ι₀₂ (rfl : _ ≫ cospanDiag q = _) V) := by
  let p := cospanDiag q
  let E : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory p := SSet.yonedaEquiv.symm e.edge
  let s := edgeTriangle p (stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂) E
  let c : simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] ⟶ X := joinMap p (SSet.const vQ)
  have hval (w : (simplicialOvercategory p) _⦋0⦌) :
      joinMap p (SSet.const w) = (simplicialOvercategoryVertexEquiv p w).val := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero]
    rfl
  have hc : IsLimitDiagram c := by
    exact Eq.mpr (congrArg IsLimitDiagram (hval vQ))
      ((isInfinityLimit_iff_isLimitDiagram p vQ).1 hvQ)
  have hcq : simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ c = p :=
    (simplicialOvercategoryHomEquiv p _ (SSet.const vQ)).2
  have s0 : stdSimplex.δ (0 : Fin 3) ≫ s = coneLeg horn₂₂.ι₀₂ ≫ c := by
    rw [coneLeg_eq, Category.assoc]
    exact δ_edgeTriangle p _ E 0 vQ
      (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero vQ))
  obtain ⟨d, hd⟩ : ∃ d : simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] ⟶ X, d = selfPullbackCone q :=
    ⟨_, rfl⟩
  have hd' : cospanConeTriangle horn₂₂.ι₀₂ ≫ d =
      stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm q.edge := by
    rw [hd]
    exact isPushout_cospanCone.inl_desc _ _ _
  have s1 : stdSimplex.δ (1 : Fin 3) ≫ s = coneLeg horn₂₂.ι₀₂ ≫ d := by
    have h := δ_edgeTriangle p (stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂) E 1 (selfPullbackVertex q)
      (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
    have h' : joinMap p (SSet.const (selfPullbackVertex q)) = d :=
      ((hval _).trans
        (congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply _))).trans
          hd.symm
    rw [h'] at h
    rw [coneLeg_eq, Category.assoc]
    exact h
  have s2 : stdSimplex.δ (2 : Fin 3) ≫ s =
      SSet.yonedaEquiv.symm (e.map (simplicialOvercategoryProjection _)).edge :=
    (δ_two_edgeTriangle p _ E).trans (SSet.yonedaEquiv_symm_comp _ _)
  have s1' : stdSimplex.δ (1 : Fin 3) ≫ s = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ≫
      SSet.yonedaEquiv.symm q.edge := by
    rw [s1, coneLeg, Category.assoc, hd', ← Category.assoc, ← Category.assoc]
    congr 1
    rw [CosimplicialObject.δ, CosimplicialObject.σ, CosimplicialObject.δ, CosimplicialObject.σ,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1; ext i : 3; fin_cases i <;> rfl
  rw [← s2, locMap_iff_of_simplex s V (by rw [s1']; exact locMap_const V _ _), s0]
  exact locMap_coneLeg_iff c hc V horn₂₂.ι₀₂ hcq

omit [X.Quasicategory] in
private theorem isWeaklyContractible_of_isHomotopyTruncated {a b : X _⦋0⦌}
    (h : IsHomotopyTruncated (-2) (HigherToposTheory.rightMappingSpace a b)) :
    IsWeaklyContractible (rightMappingSpace a b) :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso a b).hom)).1
      (by simpa only [IsHomotopyTruncated, le_refl, ite_eq_left] using h)

/-- Composition with `q : x ⟶ y` is an equivalence from the maps `V ⟶ x` to the maps `V ⟶ y`. -/
@[expose] def IsEquivalenceOnMaps (V : X _⦋0⦌) {x y : X _⦋0⦌} (q : Edge x y) : Prop :=
  IsTruncatedKanMap (-2) (edgePostcompose V q)

private theorem isEquivalenceOnMaps_iff_locMap (V : X _⦋0⦌) {x y : X _⦋0⦌} (q : Edge x y) :
    IsEquivalenceOnMaps V q ↔ LocMap V (SSet.yonedaEquiv.symm q.edge) := by
  have := rightMappingSpace_kanComplex V x
  have := rightMappingSpace_kanComplex V y
  have he (Y : SSet.{u}) : IsHomotopyTruncated (-2) Y ↔ IsWeaklyContractible Y := by
    simp only [IsHomotopyTruncated, le_refl, ite_eq_left]
  rw [locMap_iff_slice]
  constructor
  · intro h k
    obtain ⟨R⟩ := KanFibrationReplacement.nonempty (edgePostcompose V q)
    obtain ⟨φ, hφ, -⟩ := exists_sliceMappingSpace_equivalence_fiber (v := overcategoryVertex k)
      rfl q R
    exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hφ)).2 ((he _).1 (h R _))
  · intro h R z
    obtain ⟨k, rfl⟩ := (rightMappingSpaceVertexEquiv V y).symm.surjective z
    obtain ⟨φ, hφ, -⟩ := exists_sliceMappingSpace_equivalence_fiber (v := overcategoryVertex k)
      rfl q R
    exact (he _).2 ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hφ)).1 (h k))

/-- Composition with `q` is an equivalence on the maps out of `V` iff, in the slice over the
target of `q`, all mapping spaces from objects with source `V` to `q` are contractible. -/
theorem isEquivalenceOnMaps_iff (V : X _⦋0⦌) {x y : X _⦋0⦌} (q : Edge x y) :
    IsEquivalenceOnMaps V q ↔
      ∀ t : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌,
        (simplicialOvercategoryProjection _).app (op ⦋0⦌) t = V →
          IsWeaklyContractible (rightMappingSpace t (overcategoryVertex q)) :=
  (isEquivalenceOnMaps_iff_locMap V q).trans (locMap_iff_slice' q V)

private theorem locMap_of_colimits (𝒢 𝒵 : X _⦋0⦌ → Prop)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c)
    (h𝒢 : ∀ V, 𝒢 V → ∃ (K : SSet.{u}) (g : simplicialRightCone K ⟶ X) (k₀ : K _⦋0⦌),
      IsColimitDiagram g ∧ colimitConeApex g = V ∧ (∀ k, 𝒢 (coneValue g k)) ∧ 𝒵 (coneValue g k₀) ∧
        ∀ k, Nonempty (Edge k k₀))
    (n : ℕ) {x y : X _⦋0⦌} (q : Edge x y) (hq : IsTruncatedMorphism ((n : ℤ) - 2) q)
    (h𝒵 : ∀ Z, 𝒵 Z → LocMap Z (SSet.yonedaEquiv.symm q.edge)) (V : X _⦋0⦌) (hV : 𝒢 V) :
    LocMap V (SSet.yonedaEquiv.symm q.edge) := by
  induction n generalizing x y V with
  | zero =>
    rw [locMap_iff_slice']
    intro t _
    have h := ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-2) q).1
      (by simpa using hq)) t
    exact isWeaklyContractible_of_isHomotopyTruncated h
  | succ n ih =>
    obtain ⟨vQ, hvQ⟩ := hX (cospanDiag q)
    have : (simplicialOvercategory (cospanDiag q)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    obtain ⟨e⟩ : Nonempty (Edge (selfPullbackVertex q) vQ) := by
      have := rightMappingSpace_kanComplex
        (selfPullbackVertex q) vQ
      obtain ⟨w⟩ := nonempty_obj0_of_isWeaklyContractible
        (isWeaklyContractible_of_isHomotopyTruncated
          ((isTruncatedObject_neg_two_iff_isFinal vQ).2 hvQ (selfPullbackVertex q)))
      exact ⟨rightMappingSpaceVertexEquiv _ _ w⟩
    have hδ : IsTruncatedMorphism ((n : ℤ) - 2)
        (e.map (simplicialOvercategoryProjection (cospanDiag q))) := by
      have h := (isTruncatedMorphism_iff_diagonal (k := ((n + 1 : ℕ) : ℤ) - 2) (by omega) q hvQ
        e).1 hq
      rwa [show ((n + 1 : ℕ) : ℤ) - 2 - 1 = (n : ℤ) - 2 by omega] at h
    have hD (W : X _⦋0⦌) (hW : 𝒢 W) :=
      (locMap_diagonal_iff q hvQ e W).1 (ih _ hδ (fun Z hZ ↦
        (locMap_diagonal_iff q hvQ e Z).2 (isWeq_cospanDiag_of_locMap q Z (h𝒵 Z hZ))) W hW)
    obtain ⟨K, g, k₀, hg, rfl, hg𝒢, hg₀, hk₀⟩ := h𝒢 V hV
    exact locMap_coneApex g hg q k₀ hk₀ (h𝒵 _ hg₀) fun k ↦ hD _ (hg𝒢 k)

/-- Let `q` be an `(n - 2)`-truncated edge such that composition with `q` is an equivalence on the
maps out of the objects of `𝒵`. If every object of `𝒢` is the colimit of a cocone with values in
`𝒢`, all of which map to one value in `𝒵`, then composition with `q` is an equivalence on the maps
out of the objects of `𝒢`. -/
theorem isEquivalenceOnMaps_of_colimits (𝒢 𝒵 : X _⦋0⦌ → Prop)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c)
    (h𝒢 : ∀ V, 𝒢 V → ∃ (K : SSet.{u}) (g : simplicialRightCone K ⟶ X) (k₀ : K _⦋0⦌),
      IsColimitDiagram g ∧ colimitConeApex g = V ∧ (∀ k, 𝒢 (coneValue g k)) ∧ 𝒵 (coneValue g k₀) ∧
        ∀ k, Nonempty (Edge k k₀))
    (n : ℕ) {x y : X _⦋0⦌} (q : Edge x y) (hq : IsTruncatedMorphism ((n : ℤ) - 2) q)
    (h𝒵 : ∀ Z, 𝒵 Z → IsEquivalenceOnMaps Z q) (V : X _⦋0⦌) (hV : 𝒢 V) :
    IsEquivalenceOnMaps V q :=
  (isEquivalenceOnMaps_iff_locMap V q).2 (locMap_of_colimits 𝒢 𝒵 hX h𝒢 n q hq
    (fun Z hZ ↦ (isEquivalenceOnMaps_iff_locMap Z q).1 (h𝒵 Z hZ)) V hV)

omit [X.Quasicategory] in
private theorem overVertexEdgeStruct_overcategoryVertex_edge {a x : X _⦋0⦌} (f : Edge a x) :
    (overVertexEdgeStruct x (overcategoryVertex f)).edge = f.edge := by
  change SSet.yonedaEquiv (overVertexEdge x (overcategoryVertex f)) = f.edge
  rw [overVertexEdge, simplicialOvercategoryVertexEquiv_overcategoryVertex,
    Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

/-- Let `g` be a colimit cocone all of whose values map to one value `g k₀`, and let `q : x ⟶ y` be
an edge such that the space of lifts to `x` of a map `g k ⟶ y` is empty or contractible. Then a map
from the cone point to `y` lifts to `x` if its restriction to `g k₀` lifts. -/
theorem exists_comp_eq_of_coneValue {K : SSet.{u}} (g : simplicialRightCone K ⟶ X)
    (hg : IsColimitDiagram g) (k₀ : K _⦋0⦌) (hk₀ : ∀ k, Nonempty (Edge k k₀)) {x y : X _⦋0⦌}
    (q : Edge x y) (hq : ∀ k, IsTruncatedKanMap (-1) (edgePostcompose (coneValue g k) q))
    (e : Edge ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k₀)
      (SSet.yonedaEquiv (simplicialJoinInr K Δ[0])))
    (f : Edge (colimitConeApex g) y)
    (l : HomotopyCategory.mk (coneValue g k₀) ⟶ HomotopyCategory.mk x)
    (hl : l ≫ HomotopyCategory.homMk q =
      HomotopyCategory.homMk (e.map g) ≫ HomotopyCategory.homMk f) :
    ∃ m : HomotopyCategory.mk (colimitConeApex g) ⟶ HomotopyCategory.mk x,
      m ≫ HomotopyCategory.homMk q = HomotopyCategory.homMk f := by
  have : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨G, rfl, hGf⟩ := exists_lift_colimitConeApex g (overcategoryVertex f)
    (simplicialOvercategoryProjection_overcategoryVertex f)
  have hG := isColimitDiagram_of_isColimitDiagram_comp_projection _ G hg
  have hf : HomotopyCategory.homMk (overVertexEdgeStruct y (colimitConeApex G)) =
      HomotopyCategory.homMk f := congrArg HomotopyCategory.homMk
    (Edge.ext ((congrArg (fun v ↦ (overVertexEdgeStruct y v).edge) hGf).trans
      (overVertexEdgeStruct_overcategoryVertex_edge f)))
  have h (k : K _⦋0⦌) : IsHomotopyTruncated (-1)
      (rightMappingSpace (coneValue G k) (overcategoryVertex q)) := by
    have := rightMappingSpace_kanComplex (coneValue (G ≫ simplicialOvercategoryProjection _) k) x
    have := rightMappingSpace_kanComplex (coneValue (G ≫ simplicialOvercategoryProjection _) k) y
    obtain ⟨R⟩ := KanFibrationReplacement.nonempty
      (edgePostcompose (coneValue (G ≫ simplicialOvercategoryProjection _) k) q)
    obtain ⟨φ, hφ, -⟩ := exists_sliceMappingSpace_equivalence_fiber
      (overcategoryVertex_overVertexEdgeStruct y (coneValue G k)) q R
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hφ) _).2 (hq k R _)
  have h' (k : K _⦋0⦌) (hk : Nonempty (Edge (coneValue G k) (overcategoryVertex q))) :
      IsWeaklyContractible (rightMappingSpace (coneValue G k) (overcategoryVertex q)) := by
    have := rightMappingSpace_kanComplex (coneValue G k) (overcategoryVertex q)
    obtain ⟨w⟩ := hk
    suffices hc : IsHomotopyTruncated (-2) (rightMappingSpace (coneValue G k)
        (overcategoryVertex q)) by simpa only [IsHomotopyTruncated, le_refl, ite_eq_left] using hc
    refine isHomotopyTruncated_neg_two_iff.2 ?_
    refine (isHomotopyTruncated_neg_one_iff.1 (h k)).resolve_left ?_
    rintro ⟨i⟩
    exact ((i.to ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).app _
      ((rightMappingSpaceVertexEquiv _ _).symm w)).2
  have h₀ : Nonempty (Edge (coneValue G k₀) (overcategoryVertex q)) := by
    obtain ⟨l, rfl⟩ := exists_edge_of_homotopyCategory_hom l
    have w := overEdge_comp_homMk y (e.map G)
    obtain ⟨m, -⟩ := exists_edge_overcategoryVertex (f := overVertexEdgeStruct y (coneValue G k₀))
      (hl.trans ((congrArg (_ ≫ ·) hf.symm).trans w))
    rw [overcategoryVertex_overVertexEdgeStruct] at m
    exact ⟨m⟩
  have hc := isWeaklyContractible_colimitConeApex_of_edge G hG _ k₀ hk₀ h₀ h'
  have := rightMappingSpace_kanComplex (colimitConeApex G) (overcategoryVertex q)
  obtain ⟨w⟩ := nonempty_obj0_of_isWeaklyContractible hc
  have m := rightMappingSpaceVertexEquiv _ _ w
  rw [hGf] at m
  exact exists_comp_homMk_eq_of_edge m

end

end HigherAlgebra.Limits
