module

public import HigherAlgebra.Operad.SmashPattern
public import HigherAlgebra.MarkedSimplicialSet.TensorCotensor
public import HigherAlgebra.MarkedSimplicialSet.LocalFibrations
public import HigherAlgebra.Operad.NaturalPreoperad
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter3.MarkedLimits
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# Change of base along smash

The product of two operadic patterns has marked edges given by pairs of inert
arrows. Its specified cones are the decompositions in one variable with the
other fixed. The mapping-space test for this pattern uses all objects satisfying
the left marked lifting test and the two marked cone tests.

Following HA B.2.9, we pull a marked ∞-operad back along smash and check these
three conditions. An edge of the pullback is marked if its projections to the
operad and to the product base are both marked. Comparing mapping spaces then
shows that composition with smash preserves the mapping-space test.

The external product `box` lives over the product base. Composing it with smash
gives the marked product of HA 2.2.5.5. Its action on morphisms works for any
bifunctor preserving pairs of inert morphisms.
-/

@[expose] public section

open CategoryTheory Limits HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherAlgebra.MarkedOver HigherAlgebra.SimplicialCategory
open HigherToposTheory (MarkedSSet MarkedSSetOver simplicialGeometricWeakEquivalences)
open HigherToposTheory.MarkedSSet (sharpMapOverPrecomp sharpSliceEnrichment_whiskerRight)
open MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.SmashPattern

noncomputable section

/-- The category of ∞-preoperads. -/
abbrev POp := MarkedOver inertEdges.{u}
/-- Marked objects over the product base with pairs of inert edges. -/
abbrev ProdOp := MarkedOver productEdges.{u}

variable {F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u}}
  {h : ∀ M N, F.obj (M, N) = FinitePointed.obj (M.arity * N.arity)}
  (ha : Action F h)

/-- The left marked lifting test and both cone tests for the product of the patterns. -/
def TestObject (W : ProdOp.{u}) : Prop :=
  let f := (isTerminalBase productEdges_const).from W
  (leftMarkedAnodyneOver productEdges).rlp f ∧
    ∀ {J : Type u} (d : shape J ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u}),
      ProductCone d → HasMarkedLimits d f ∧ LiftsMarkedCones d f

/-- Mapping-space test for weak equivalences over the product of the patterns. -/
def ProductEquivalence {A B : ProdOp.{u}} (i : A ⟶ B) : Prop :=
  ∀ W, TestObject W → simplicialGeometricWeakEquivalences (precomp i W)

/-- Composition along the nerve of smash. -/
def push (ha : Action F h) (A : ProdOp.{u}) : POp.{u} :=
  ⟨MarkedSSetOver.mk A.obj.left (A.obj.hom.hom ≫ baseMap F),
    fun e he ↦ by rw [← Category.assoc]; exact productEdges_map ha _ (A.property e he)⟩

/-- Postcompose the base maps of the source and target with smash. -/
def pushMap {A B : ProdOp.{u}} (i : A ⟶ B) : push ha A ⟶ push ha B :=
  ObjectProperty.homMk (Over.homMk i.hom.left (MarkedSSet.hom_ext (by
    change i.hom.left.hom ≫ B.obj.hom.hom ≫ baseMap F = A.obj.hom.hom ≫ baseMap F
    rw [← Category.assoc, hom_comp])))

variable (F) in
/-- A marked pullback using the product marking on the new base. -/
def pull (Z : POp.{u}) : ProdOp.{u} :=
  let p := Z.obj.hom.hom
  let W : MarkedSSet.{u} :=
    { obj := pullback p (baseMap F)
      marked := {e | e ≫ pullback.fst _ _ ∈ Z.obj.left.marked ∧
        e ≫ pullback.snd _ _ ∈ productEdges}
      const_mem x := ⟨by rw [SSet.const_comp]; exact Z.obj.left.const_mem _,
        by rw [SSet.const_comp]; exact productEdges_const _⟩ }
  ⟨MarkedSSetOver.mk W (pullback.snd _ _), fun _ he ↦ he.2⟩

include ha in
private theorem pull_lifts {Z : POp.{u}} (hz : IsMarkedOperad Z) :
    (leftMarkedAnodyneOver productEdges).rlp
      ((isTerminalBase productEdges_const).from (pull F Z)) := by
  have : HasTerminal POp.{u} := (isTerminalBase const_mem_inertEdges).hasTerminal
  obtain ⟨hx, hp, hm⟩ := hz
  have hl := (isLocal_leftMarkedAnodyneOver_iff_hasInertLifts (Z := Z)).2
    ⟨(HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 hx, hm, hp.1⟩
  let p := (isTerminalBase const_mem_inertEdges).from Z
  let q := (isTerminalBase productEdges_const).from (pull F Z)
  let g : (base productEdges_const.{u}).obj.left ⟶ (base const_mem_inertEdges.{u}).obj.left :=
    ⟨baseMap F, fun he ↦ productEdges_map ha _ he⟩
  let f : (pull F Z).obj.left ⟶ Z.obj.left := ⟨pullback.fst _ _, fun he ↦ he.1⟩
  have pb : IsPullback f q.hom.left p.hom.left g :=
    MarkedSSet.isPullback_of_marked_iff (IsPullback.of_hasPullback _ _) (fun _ ↦ Iff.rfl)
  exact (leftMarkedAnodyneOver_rlp_iff q).2 (leftMarkedAnodyne.rlp.of_isPullback pb
    ((leftMarkedAnodyneOver_rlp_iff p).1
      ((isLocal_leftMarkedAnodyneOver_iff const_mem_inertEdges p).1 hl)))

include ha in
/-- Pullback along smash takes a marked ∞-operad to a test object for the product. -/
theorem pull_test {Z : POp.{u}} (hz : IsMarkedOperad Z) : TestObject (pull F Z) := by
  refine ⟨pull_lifts ha hz, fun {J} d hd ↦ ?_⟩
  let p := Z.obj.hom.hom
  let l := pullback.fst p (baseMap F)
  let r := pullback.snd p (baseMap F)
  have pb : IsPullback l r p (baseMap F) := IsPullback.of_hasPullback _ _
  have hp : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2
    hz.choose
  obtain ⟨lim, ext⟩ := (hd.map ha).tests hz
  unfold HasMarkedLimits LiftsMarkedCones at *
  rw [hom_base] at lim ext ⊢
  constructor
  · intro c hc
    apply isRelativeLimitDiagram_of_isPullback pb
    refine lim (c ≫ l) ⟨?_, fun i ↦ ?_⟩
    · erw [Category.assoc, pb.w, ← Category.assoc]
      exact congrArg (· ≫ baseMap F) hc.1
    · erw [← Category.assoc]
      exact (hc.2 i).1
  · intro z c hc hw
    obtain rfl : c = d := (Category.comp_id _).symm.trans hc.1
    have hm : IsMarkedCone (c ≫ baseMap F) (base const_mem_inertEdges) (c ≫ baseMap F) := by
      refine ⟨Category.comp_id _, fun i ↦ ?_⟩
      erw [← Category.assoc]
      exact productEdges_map ha _ (hc.2 i)
    obtain ⟨y, hy, hy', hy''⟩ := ext (z ≫ l) _ hm (by
      erw [Category.assoc, pb.w, ← Category.assoc, hw, Category.assoc])
    let w := pb.lift y c hy''
    have wl : w ≫ l = y := pb.lift_fst _ _ _
    have wr : w ≫ r = c := pb.lift_snd _ _ _
    refine ⟨w, ⟨wr, fun i ↦ ?_⟩, ?_, wr⟩
    · change ((discreteConeLeg i ≫ w) ≫ l ∈ Z.obj.left.marked) ∧
        ((discreteConeLeg i ≫ w) ≫ r ∈ productEdges)
      erw [Category.assoc _ w l, wl, Category.assoc _ w r, wr]
      exact ⟨hy.2 i, hc.2 i⟩
    · apply pb.hom_ext
      · erw [Category.assoc _ w l, wl]
        exact hy'
      · erw [Category.assoc _ w r, wr]
        exact hw.symm

/-- A map over smash lifts uniquely to the pullback. The second marking
condition is precisely the defining property of an object of `ProdOp`. -/
private def pullHomEquiv (A : ProdOp.{u}) (Z : POp.{u}) :
    (A ⟶ pull F Z) ≃ (push ha A ⟶ Z) where
  toFun f := ObjectProperty.homMk (Over.homMk
    (f.hom.left ≫ ⟨pullback.fst _ _, fun he ↦ he.1⟩) (MarkedSSet.hom_ext (by
      change (f.hom.left.hom ≫ pullback.fst Z.obj.hom.hom (baseMap F)) ≫ Z.obj.hom.hom =
        A.obj.hom.hom ≫ baseMap F
      erw [Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ baseMap F) (hom_comp f))))
  invFun f := by
    have h : f.hom.left.hom ≫ Z.obj.hom.hom = A.obj.hom.hom ≫ baseMap F := hom_comp f
    refine ObjectProperty.homMk (Over.homMk ⟨pullback.lift _ _ h, ?_⟩
      (MarkedSSet.hom_ext (pullback.lift_snd _ _ h)))
    intro e he
    change ((e ≫ pullback.lift _ _ h) ≫ pullback.fst _ _ ∈ Z.obj.left.marked) ∧
      ((e ≫ pullback.lift _ _ h) ≫ pullback.snd _ _ ∈ productEdges)
    erw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_snd]
    exact ⟨f.hom.left.map_mem he, A.property _ he⟩
  left_inv f := by
    apply MarkedOver.hom_ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (hom_comp f).symm
  right_inv f := MarkedOver.hom_ext (pullback.lift_fst _ _ _)

/-- Composition with smash commutes with tensoring by a simplicial parameter. -/
private def families (A : ProdOp.{u}) (Z : POp.{u}) (K : SSet.{u}) :
    (K ⟶ (A ⟶[SSet.{u}] pull F Z)) ≃ (K ⟶ (push ha A ⟶[SSet.{u}] Z)) :=
  (tensorHomEquiv K A _).trans ((pullHomEquiv ha (((tensor productEdges).obj A).obj K) Z).trans
    (tensorHomEquiv K (push ha A) Z).symm)

private theorem families_apply (A : ProdOp.{u}) (Z : POp.{u}) {K : SSet.{u}}
    (f : K ⟶ (A ⟶[SSet.{u}] pull F Z)) :
    tensorHomEquiv K (push ha A) Z (families ha A Z K f) =
      pullHomEquiv ha (((tensor productEdges).obj A).obj K) Z (tensorHomEquiv K A _ f) :=
  Equiv.apply_symm_apply (tensorHomEquiv K (push ha A) Z) _

private def comparison (A : ProdOp.{u}) (Z : POp.{u}) :
    (A ⟶[SSet.{u}] pull F Z) ⟶ (push ha A ⟶[SSet.{u}] Z) :=
  families ha A Z _ (𝟙 _)

private theorem comp_comparison (A : ProdOp.{u}) (Z : POp.{u}) {K : SSet.{u}}
    (f : K ⟶ (A ⟶[SSet.{u}] pull F Z)) :
    f ≫ comparison ha A Z = families ha A Z K f := by
  apply (tensorHomEquiv K _ _).injective
  rw [tensorHomEquiv_comp_left]
  unfold comparison
  conv_rhs => erw [families_apply]
  conv_lhs => erw [families_apply]
  conv_rhs => rw [← Category.comp_id f, tensorHomEquiv_comp_left]
  exact MarkedOver.hom_ext rfl

private theorem comparison_isIso (A : ProdOp.{u}) (Z : POp.{u}) :
    IsIso (comparison ha A Z) := by
  apply isIso_of_yoneda_map_bijective
  intro K
  change Function.Bijective (fun f : K ⟶ _ ↦ f ≫ comparison ha A Z)
  rw [funext (comp_comparison ha A Z (K := K))]
  exact (families ha A Z K).bijective

private theorem push_equivalence_iff {A B : ProdOp.{u}} (i : A ⟶ B) (Z : POp.{u}) :
    simplicialGeometricWeakEquivalences (precomp i (pull F Z)) ↔
      simplicialGeometricWeakEquivalences (precomp (pushMap ha i) Z) := by
  have := comparison_isIso ha A Z
  have := comparison_isIso ha B Z
  refine simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk (asIso (comparison ha B Z)) (asIso (comparison ha A Z)) ?_)
  change comparison ha B Z ≫ precomp (pushMap ha i) Z =
    precomp i (pull F Z) ≫ comparison ha A Z
  rw [comp_comparison]
  unfold comparison
  apply (tensorHomEquiv _ _ _).injective
  rw [precomp, tensorHomEquiv_naturality_left]
  conv_rhs => erw [families_apply]
  conv_lhs => erw [families_apply]
  rw [precomp, ← Category.id_comp (eHomWhiskerRight _ _ _), tensorHomEquiv_naturality_left]
  exact MarkedOver.hom_ext rfl

/-- The weak-equivalence implication of B.2.9 for the operadic smash pattern. -/
theorem push_equivalence {A B : ProdOp.{u}} (i : A ⟶ B) (hi : ProductEquivalence i)
    (Z : POp.{u}) (hz : IsMarkedOperad Z) :
    simplicialGeometricWeakEquivalences (sharpMapOverPrecomp (pushMap ha i).hom Z.obj) := by
  rw [← sharpSliceEnrichment_whiskerRight]
  exact (push_equivalence_iff ha i Z).1 (hi (pull F Z) (pull_test ha hz))

/-- External product over the two copies of the base, before composing with smash. -/
def box (A B : POp.{u}) : ProdOp.{u} :=
  ⟨MarkedSSetOver.mk (A.obj.left ⊗ B.obj.left) (A.obj.hom.hom ⊗ₘ B.obj.hom.hom), by
    intro e he
    obtain ⟨h₁, h₂⟩ := (MarkedSSet.mem_tensorObj_marked_iff A.obj.left B.obj.left e).1 he
    change (Δ[1] : SSet.{u}) ⟶ A.obj.left.obj ⊗ B.obj.left.obj at e
    change e ≫ (A.obj.hom.hom ⊗ₘ B.obj.hom.hom) ∈ productEdges
    constructor
    · erw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst, ← Category.assoc]
      exact A.property _ h₁
    · erw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, ← Category.assoc]
      exact B.property _ h₂⟩

variable {A A' B B' : POp.{u}}

/-- The external product of maps over the two copies of the base. -/
def boxMap (i : A ⟶ A') (j : B ⟶ B') : box A B ⟶ box A' B' :=
  ObjectProperty.homMk (Over.homMk (i.hom.left ⊗ₘ j.hom.left) (MarkedSSet.hom_ext (by
    change (i.hom.left.hom ⊗ₘ j.hom.left.hom) ≫ (A'.obj.hom.hom ⊗ₘ B'.obj.hom.hom) =
      A.obj.hom.hom ⊗ₘ B.obj.hom.hom
    rw [tensorHom_comp_tensorHom, hom_comp, hom_comp])))

end

end HigherAlgebra.Operad.SmashPattern

namespace HigherAlgebra.Operad

open HigherAlgebra.FinitePointed (IsInert)

variable (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
  (hF : ∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N'),
    IsInert f → IsInert g → IsInert (F.map (CategoryTheory.Prod.mkHom f g)))
  {A A' B B' : MarkedOver inertEdges.{u}}

/-- The action of `preoperadProductOver` on a pair of morphisms. For smash this is
the external product of the two maps followed by change of base. -/
noncomputable def preoperadProductMap (i : A ⟶ A') (j : B ⟶ B') :
    preoperadProductOver F hF A B ⟶ preoperadProductOver F hF A' B' :=
  ObjectProperty.homMk (Over.homMk (SmashPattern.boxMap i j).hom.left (MarkedSSet.hom_ext (by
    change (SmashPattern.boxMap i j).hom.left.hom ≫
      (SmashPattern.box A' B').obj.hom.hom ≫ SmashPattern.baseMap F =
      (SmashPattern.box A B).obj.hom.hom ≫ SmashPattern.baseMap F
    rw [← Category.assoc, hom_comp])))

/-- Forgetting the base of the product map gives the product of marked maps. -/
theorem preoperadProductMap_left (i : A ⟶ A') (j : B ⟶ B') :
    (preoperadProductMap F hF i j).hom.left = i.hom.left ⊗ₘ j.hom.left := rfl

end HigherAlgebra.Operad
