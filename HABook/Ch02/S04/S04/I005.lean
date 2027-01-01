module

import HigherAlgebra.Quasicategory.FunctorSubcategories
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import all HigherAlgebra.Quasicategory.MapsOverSubcategory
import HigherAlgebra.Quasicategory.CocartesianLifts
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.NerveJoin
import HigherAlgebra.Fibrations.HornExtensions
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Quasicategory.EdgeTransport
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherAlgebra.Quasicategory.CocartesianCommaObject
import all HigherAlgebra.Quasicategory.RelativeLimitBaseChange
import all HigherAlgebra.SimplicialSet.LeftConeOnTargets
import all HigherAlgebra.Pointed.SuspensionPullbacks
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.FiberProducts
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Quasicategory.TransportMappingSpaces
import HigherAlgebra.Quasicategory.CocartesianFamilies
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import HigherToposTheory.Chapter5.AccessibleProducts
import all HigherAlgebra.Quasicategory.CocartesianEdgePrecomposition
public import HASpec.Ch02.S04.S04.I005
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.PointwiseKanExtension HigherAlgebra.Quasicategory
open scoped Simplicial CategoryTheory.Prod
universe u
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpacePostcompose)
namespace HABook

/-- Over a thin nerve, (R) leaves only the probes over the cone vertex. -/
private theorem globalLimitTest {C : Type u} [SmallCategory C] [Quiver.IsThin C]
    {Y : SSet.{u}} [Y.Quasicategory] {q : Y ⟶ nerve C} {I : Type u}
    {c : simplicialLeftCone (nerve (Discrete I)) ⟶ Y} {z : Y _⦋0⦌} {t : I → Y _⦋0⦌}
    {e : ∀ s, Edge z (t s)}
    (hc : simplicialLeftConePoint.app _ ≫ c = SSet.const z)
    (he : ∀ s, discreteConeLeg s ≫ c = SSet.yonedaEquiv.symm (e s).edge)
    {N : C} {R : I → C} {r : ∀ s, N ⟶ R s} (hr : ∀ s, EdgeOver q (e s) (r s))
    (hN : q.app (op ⦋0⦌) z = ComposableArrows.mk₀ N)
    (hEarlier : ∀ (y : Y _⦋0⦌) (M : C), (M ⟶ N) → M ≠ N →
      q.app (op ⦋0⦌) y = ComposableArrows.mk₀ M →
      HasSimplicialHomotopyInverse (Pi.lift fun s ↦ rightMappingSpacePostcompose y (e s))) :
    IsRelativeLimitDiagram q c ↔
      ∀ (y : Y _⦋0⦌), q.app (op ⦋0⦌) y = ComposableArrows.mk₀ N →
        HasSimplicialHomotopyInverse (Pi.lift fun s ↦ rightMappingSpacePostcompose y (e s)) := by
  rw [isRelativeLimitDiagram_iff_isMappingSpaceProduct hc he hr hN]
  constructor
  · intro h y hy
    exact (isMappingSpaceProduct_iff_of_isThin hy hN hr).1 (h y N (𝟙 N) hy)
  · intro h y M f hy
    apply (isMappingSpaceProduct_iff_of_isThin hy hN hr).2
    by_cases hM : M = N
    · subst M
      exact h y hy
    exact hEarlier y M f hM hy
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open HomotopicalAlgebra

/-- The last-fiber transports and (R) exhibit every family of cocartesian lifts as a
relative limit, including the empty family. Only the displayed transports are required. -/
private theorem limitOfLastCylinders {C : Type u} [SmallCategory C] [Quiver.IsThin C]
    {Y : SSet.{u}} [Y.Quasicategory] {q : Y ⟶ nerve C} {I : Type u}
    {N : C} {R : I → C} {r : ∀ i, N ⟶ R i}
    {A : SSet.{u}} {B : I → SSet.{u}} {k : A ⟶ Y} {s : A ⟶ Δ[0]}
    (hA : IsPullback k s q (SSet.const (ComposableArrows.mk₀ N))) {l : ∀ i, B i ⟶ Y}
    {t : ∀ i, B i ⟶ Δ[0]}
    (hB : ∀ i, IsPullback (l i) (t i) q (SSet.const (ComposableArrows.mk₀ (R i))))
    (F : A ⟶ ∏ᶜ B) (H : I → (A ⊗ Δ[1] ⟶ Y)) (h₀ : ∀ i, ι₀ ≫ H i = k)
    (h₁ : ∀ i, ι₁ ≫ H i = (F ≫ Pi.π B i) ≫ l i)
    (hp : ∀ i, H i ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (r i)))
    (hco : ∀ i, ∀ a : A _⦋0⦌, IsCocartesianEdge q (lift (SSet.const a) (𝟙 _) ≫ H i))
    (hF : categoricalEquivalences F)
    {c : simplicialLeftCone (nerve (Discrete I)) ⟶ Y} {z : Y _⦋0⦌} {w : I → Y _⦋0⦌}
    {e : ∀ i, Edge z (w i)}
    (hc : simplicialLeftConePoint.app _ ≫ c = SSet.const z)
    (he : ∀ i, discreteConeLeg i ≫ c = SSet.yonedaEquiv.symm (e i).edge)
    (hr : ∀ i, IsCocartesianLift q (e i) (r i))
    (hN : q.app (op ⦋0⦌) z = ComposableArrows.mk₀ N)
    (hEarlier : ∀ (y : Y _⦋0⦌) (M : C), (M ⟶ N) → M ≠ N →
      q.app (op ⦋0⦌) y = ComposableArrows.mk₀ M →
      HasSimplicialHomotopyInverse (Pi.lift fun i ↦ rightMappingSpacePostcompose y (e i))) :
    IsRelativeLimitDiagram q c := by
  have : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have qf {D : SSet.{u}} {i : D ⟶ Y} {v : D ⟶ Δ[0]} {M : C}
      (sq : IsPullback i v q (SSet.const (ComposableArrows.mk₀ M))) : D.Quasicategory :=
    have : InnerFibration v := (innerFibration_iff _).2
      (innerFibrations.of_isPullback sq (mem_innerFibrations q))
    quasicategory_of_innerFibration v
  have := qf hA
  have : (∏ᶜ B).Quasicategory := quasicategory_pi_of_factors fun i ↦ qf (hB i)
  have surj (a : Y _⦋0⦌) (ha : q.app (op ⦋0⦌) a = ComposableArrows.mk₀ N) :
      ∃ b, k.app (op ⦋0⦌) b = a := by
    obtain ⟨b, hb, -⟩ := Types.exists_of_isPullback
      (hA.map ((evaluation _ _).obj (op ⦋0⦌))) a (stdSimplex.obj₀Equiv.symm 0) ha
    exact ⟨b, hb⟩
  apply (globalLimitTest hc he (fun i ↦ (hr i).1) hN hEarlier).2
  intro y hy
  obtain ⟨a, rfl⟩ := surj y hy
  obtain ⟨b, rfl⟩ := surj z hN
  choose d hd using fun i ↦ exists_edge_of_cylinder (H i) (h₀ i) (h₁ i) b
  have m := (isMappingSpaceProduct_iff_of_cocartesian_cylinder hA hB F H h₀ h₁ hp hco a b d hd).2
    (((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse F).1 hF).2 a b)
  exact (isMappingSpaceProduct_iff_of_isThin (f := 𝟙 N) hy hN (fun i ↦ (hr i).1)).1
    (m.of_isCocartesianLift (fun i ↦ ⟨edgeOver_of_cylinder (hp i) (hd i), by
      rw [hd]; exact hco i b⟩) hr)

/-- A family of last-cone transports, viewed in the total space over the nerve. -/
private theorem computesLast {C : Type u} [SmallCategory C] [Quiver.IsThin C]
    {X Y : SSet.{u}} [Y.Quasicategory] {p : X ⟶ nerve C} {q : Y ⟶ nerve C} {I : Type u}
    {N : C} {R : I → C} (r : ∀ i, N ⟶ R i)
    {T : ObjectProperty X.HomotopyCategory}
    (a : OutsideVertex T → I → ((Δ[1] : SSet.{u}) ⟶ X))
    (ha : ∀ x, IsLeftAnodyneFamily T x.val (a x))
    (hx : ∀ x : OutsideVertex T, p.app (op ⦋0⦌) x.val = ComposableArrows.mk₀ N)
    (hb : ∀ x i, a x i ≫ p = nerveEdge (r i))
    (F : nerveFiber q N ⟶ ∏ᶜ fun i ↦ nerveFiber q (R i))
    (hF : categoricalEquivalences F)
    (ht : ∀ i, IsFiberTransport q (r i) (F ≫ Pi.π _ i))
    (hR : ∀ (y z : Y _⦋0⦌) (w : I → Y _⦋0⦌) (e : ∀ i, Edge z (w i))
      (M : C), (M ⟶ N) → M ≠ N → q.app (op ⦋0⦌) y = ComposableArrows.mk₀ M →
      q.app (op ⦋0⦌) z = ComposableArrows.mk₀ N → (∀ i, IsCocartesianLift q (e i) (r i)) →
      HasSimplicialHomotopyInverse (Pi.lift fun i ↦ rightMappingSpacePostcompose y (e i))) :
    ComputesRightKanExtensions T q p q (I := fun _ ↦ I) a := by
  refine ⟨ha, ?_, ?_⟩
  · intro x c hpoint hlegs hco
    obtain ⟨z, hz⟩ : ∃ z, simplicialLeftConePoint.app _ ≫ c = SSet.const z :=
      ⟨SSet.yonedaEquiv _, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
    rw [hz, SSet.const_comp, hx] at hpoint
    have hN := const_vertex_injective hpoint
    have leg (i : I) : ∃ w, ∃ d : Edge z w,
        SSet.yonedaEquiv.symm d.edge = discreteConeLeg i ≫ c := by
      have h : stdSimplex.δ 1 ≫ discreteConeLeg i ≫ c = SSet.const z := by
        rw [← Category.assoc, δ_one_discreteConeLeg, hz]
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
      obtain rfl := const_vertex_injective h
      exact ⟨_, HigherAlgebra.Quasicategories.exists_edge_eq _⟩
    choose w e he using leg
    have hr (i : I) : IsCocartesianLift q (e i) (r i) := by
      refine ⟨?_, by rw [he]; exact hco i⟩
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, he, hlegs, hb]
      rfl
    choose H h₀ h₁ hp hc using ht
    exact limitOfLastCylinders (IsPullback.of_hasPullback q _)
      (fun i ↦ IsPullback.of_hasPullback q _) F H h₀ h₁ hp hc hF hz
      (fun i ↦ (he i).symm) hr hN (fun y M f h hy ↦ hR y z w e M f h hy hN hr)
  · intro x z hz
    have : (∏ᶜ fun i ↦ nerveFiber q (R i)).Quasicategory :=
      quasicategory_pi_of_factors fun _ ↦ inferInstance
    obtain ⟨w, e, hw, he⟩ := (essSurj_mapHomotopyCategory_iff_of_isFiberTransport ht).1
      ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse F).1 hF).1 z
      fun i ↦ by
        have h := hz i
        rw [hb, δ_zero_nerveEdge, SSet.const_comp] at h
        exact const_vertex_injective h
    refine ⟨w, fun i ↦ SSet.yonedaEquiv.symm (e i).edge, hw.trans (hx x).symm, fun i ↦
      ⟨(e i).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _),
       (e i).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _), ?_, (he i).2⟩⟩
    rw [hb, SSet.yonedaEquiv_symm_comp, (he i).1]
    rfl

private abbrev ChainLeaves (n : ℕ) (I : Type u) :=
  Join (ULift.{u} (Fin (n + 1))) (Discrete I)

private abbrev lastObj (n : ℕ) (I : Type u) : ChainLeaves n I :=
  Join.left ⟨Fin.last n⟩

private abbrev leaf (n : ℕ) {I : Type u} (i : I) : ChainLeaves n I :=
  Join.right ⟨i⟩

private def legArrow (n : ℕ) {I : Type u} (i : I) : lastObj n I ⟶ leaf n i :=
  PUnit.unit

private theorem afterLast {n : ℕ} {I : Type u} {b : ChainLeaves n I}
    (f : lastObj n I ⟶ b) (h : b ≠ lastObj n I) : ∃ i, b = leaf n i := by
  cases b with
  | left a =>
    exact (h (congrArg Join.left (ULift.down_injective
      (le_antisymm (Fin.le_last _) f.down.le)))).elim
  | right a => exact ⟨a.as, rfl⟩

private theorem afterLeaf {n : ℕ} {I : Type u} {b : ChainLeaves n I} {i : I}
    (f : leaf n i ⟶ b) : b = leaf n i := by
  cases b with
  | left a => exact (Join.false_of_right_to_left f).elim
  | right a => exact congrArg Join.right (Discrete.ext (Discrete.eq_of_hom f.down).symm)

private theorem fromZero {C : Type u} [SmallCategory C] {m : ℕ}
    (d : (Δ[m] : SSet.{u}) ⟶ nerve C) (x : (Δ[m] : SSet.{u}) _⦋0⦌) :
    Nonempty (((d.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0) ⟶
      (d.app (op ⦋0⦌) x).obj 0) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  have h (j : Fin (m+1)) : (d.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)).obj 0 =
      (SSet.yonedaEquiv d).obj j := by
    exact congrArg (fun F : (nerve C) _⦋0⦌ ↦ F.obj 0)
      (ConcreteCategory.congr_hom (d.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)))
  rw [h, h]
  exact ⟨(SSet.yonedaEquiv d).map (homOfLE (Fin.zero_le i))⟩

private theorem coneArrow {C : Type u} [SmallCategory C] {K : SSet.{u}}
    (d : simplicialLeftCone K ⟶ nerve C) {N : C}
    (h : simplicialLeftConePoint.app _ ≫ d = SSet.const (nerveVertex N)) (x : K _⦋0⦌) :
    Nonempty (N ⟶ ((simplicialLeftConeDiagram.app K ≫ d).app (op ⦋0⦌) x).obj 0) := by
  let J : simplicialLeftCone (Δ[0] : SSet.{u}) ≅ Δ[1] := LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0
  have J₁ : stdSimplex.δ 1 ≫ J.inv = simplicialLeftConePoint.app _ :=
    (Iso.comp_inv_eq _).2 (((LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).trans
      (congrArg stdSimplex.map (by decide))).symm)
  have J₀ : stdSimplex.δ 0 ≫ J.inv = simplicialLeftConeDiagram.app (Δ[0] : SSet.{u}) :=
    (Iso.comp_inv_eq _).2 (((LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).trans
      (congrArg stdSimplex.map (by decide))).symm)
  let e := J.inv ≫ simplicialLeftConeFunctor.map (SSet.const x : Δ[0] ⟶ K) ≫ d
  have h₁ : stdSimplex.δ 1 ≫ e = SSet.const (nerveVertex N) := by
    unfold e
    rw [← Category.assoc, J₁, ← simplicialLeftConePoint.naturality_assoc, h]
    exact Category.id_comp _
  have h₀ : stdSimplex.δ 0 ≫ e =
      SSet.const ((simplicialLeftConeDiagram.app K ≫ d).app (op ⦋0⦌) x) := by
    unfold e
    rw [← Category.assoc, J₀, ← simplicialLeftConeDiagram.naturality_assoc, Functor.id_map, SSet.const_comp]
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h₁
  rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h₀
  have a := fromZero e (stdSimplex.obj₀Equiv.symm 1)
  rw [const_vertex_injective h₁, const_vertex_injective h₀] at a
  exact a

/-- From the last vertex a simplex in the opposite face join must be constant at a leaf. -/
private theorem uniqueLeaf {n m : ℕ} {I : Type u}
    (d : simplicialLeftCone Δ[m] ⟶ nerve (ChainLeaves n I))
    (h : simplicialLeftConePoint.app _ ≫ d = SSet.const (nerveVertex (lastObj n I)))
    (hout : ∀ x : (Δ[m] : SSet.{u}) _⦋0⦌,
      ((simplicialLeftConeDiagram.app _ ≫ d).app (op ⦋0⦌) x).obj 0 ≠ lastObj n I) :
    ∃! i, d = edgeCone (nerveEdge (legArrow n i)) Δ[m] := by
  have : Quiver.IsThin (ChainLeaves n I) := isThin_join _ _
  let b := simplicialLeftConeDiagram.app _ ≫ d
  let v : (Δ[m] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨i, hi⟩ := afterLast (coneArrow d h v).some (hout v)
  have hb : b = SSet.const (nerveVertex (leaf n i)) := by
    apply HigherAlgebra.Pointed.nerve_thin_hom_ext
    intro x
    have a := fromZero b x
    change (b.app (op ⦋0⦌) v).obj 0 = leaf n i at hi
    change Nonempty ((b.app (op ⦋0⦌) v).obj 0 ⟶ _) at a
    rw [hi] at a
    exact ComposableArrows.ext₀ (afterLeaf a.some)
  refine ⟨i, ?_, fun j hj ↦ ?_⟩
  · apply HigherAlgebra.Pointed.nerve_thin_hom_ext
    intro z
    rcases simplicialJoin_vertex_mem_range _ _ z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ConcreteCategory.congr_hom (congr_app (h.trans
        ((point_comp_edgeCone _ _).trans (δ_one_nerveEdge (legArrow n i))).symm) _) x
    · exact ConcreteCategory.congr_hom (congr_app (hb.trans
        ((diagram_comp_edgeCone (nerveEdge (legArrow n i)) Δ[m]).trans (by rw [δ_zero_nerveEdge, SSet.comp_const])).symm) _) x
  · have a := hb
    unfold b at a
    rw [hj, diagram_comp_edgeCone, δ_zero_nerveEdge, SSet.comp_const] at a
    have eq : leaf n j = leaf n i := congrArg (fun t ↦ t.obj 0)
      (ConcreteCategory.congr_hom (congr_app a _) v)
    exact Discrete.mk.inj (Join.right.inj eq)

private def away {X : SSet.{u}} {n : ℕ} {I : Type u} (p : X ⟶ nerve (ChainLeaves n I)) :
    ObjectProperty X.HomotopyCategory :=
  fun x ↦ (p.app (op ⦋0⦌) (HomotopyCategory.objEquiv x)).obj 0 ≠ lastObj n I

private theorem lastFamily {X : SSet.{u}} {n : ℕ} {I : Type u}
    {p : X ⟶ nerve (ChainLeaves n I)} (x : OutsideVertex (away p))
    (a : I → ((Δ[1] : SSet.{u}) ⟶ X))
    (hs : ∀ i, stdSimplex.δ 1 ≫ a i = SSet.const x.val)
    (hp : ∀ i, a i ≫ p = nerveEdge (legArrow n i))
    (hc : ∀ i, IsCocartesianEdge p (a i)) :
    IsLeftAnodyneFamily (away p) x.val a := by
  have hx : p.app (op ⦋0⦌) x.val = nerveVertex (lastObj n I) :=
    ComposableArrows.ext₀ (Classical.byContradiction fun h ↦ x.property (by rwa [vertexAt_zero]))
  refine isLeftAnodyneFamily_of_isCocartesianEdge hs hc (fun i b hb ↦ ?_)
    fun m f g hf hg ↦ ?_
  · rw [hp, δ_zero_nerveEdge] at hb
    change (p.app _ b).obj 0 ≠ _
    rw [const_vertex_injective hb]
    exact fun h ↦ by cases h
  · simp only [hp]
    apply uniqueLeaf
    · rw [← Category.assoc, hf, SSet.const_comp, hx]
    · rw [← Category.assoc, hg]
      intro z
      exact (mem_fullSubcategory_obj_zero (away p) _).1 (g.app (op ⦋0⦌) z).property

private theorem constAt {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const (X := X) y).app (op ⦋0⦌) x = y := by
  have h := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.yonedaEquiv.symm x) y)
  rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h

private theorem categoricalOverChain {Y : SSet.{u}} [Y.Quasicategory] {n : ℕ} {I : Type u}
    (q : Y ⟶ nerve (ChainLeaves n I)) : categoricalFibrations q := by
  have : Quiver.IsThin (ChainLeaves n I) := isThin_join _ _
  have sk : Skeletal (ChainLeaves n I) :=
    skeletal_join (fun _ _ h ↦ le_antisymm h.some.hom.le h.some.inv.le)
      (fun _ _ h ↦ Discrete.ext (Discrete.eq_of_hom h.some.hom))
  refine (categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges q).2
    ⟨(innerFibration_nerve_iff_quasicategory q).2 ‹_›, ?_⟩
  intro a e ha he
  obtain ⟨d, hd⟩ := HigherAlgebra.Quasicategories.exists_edge_eq e
  have inv : Nonempty d.InvStruct := by
    obtain ⟨i⟩ := he
    exact ⟨i.ofEq ((congrArg SSet.yonedaEquiv hd.symm).trans (Equiv.apply_symm_apply _ _))⟩
  have arrow {x y : (nerve (ChainLeaves n I)) _⦋0⦌} (g : Edge x y) : Nonempty (x.obj 0 ⟶ y.obj 0) :=
    ⟨(exists_edgeOver (p := 𝟙 _) g (ComposableArrows.ext₀ rfl)
      (ComposableArrows.ext₀ rfl)).choose⟩
  have eq : e.app _ (stdSimplex.obj₀Equiv.symm 0) = e.app _ (stdSimplex.obj₀Equiv.symm 1) :=
    ComposableArrows.ext₀ (sk ⟨⟨(arrow d).some, (arrow inv.some.inv).some,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩)
  refine ⟨stdSimplex.isTerminalObj₀.from _ ≫ a, ?_, ?_, ?_⟩
  · rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 1 ≫ _) (𝟙 _),
      Category.id_comp]
  · rw [Category.assoc, ha, stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.comp_const]
    apply HigherAlgebra.Pointed.nerve_thin_hom_ext
    intro z
    rw [constAt]
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
    fin_cases j
    · rfl
    · exact eq
  · refine ⟨(Edge.InvStruct.invStructId (SSet.yonedaEquiv a)).ofEq ?_⟩
    rw [Edge.mk'_edge, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.map (SimplexCategory.σ (0 : Fin 1))), ← SSet.yonedaEquiv_naturality]
    rfl

private def LastLift {X : SSet.{u}} {n : ℕ} {I : Type u}
    (p : X ⟶ nerve (ChainLeaves n I)) (x : OutsideVertex (away p)) (i : I)
    (a : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  stdSimplex.δ 1 ≫ a = SSet.const x.val ∧ a ≫ p = nerveEdge (legArrow n i) ∧ IsCocartesianEdge p a

/-- Right Kan restriction to the complement of the last vertex. The reverse implication
tests every possible family of lifts, so the predicate concerns all the specified edges. -/
private theorem lastRestriction {n : ℕ} {I : Type u} {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ nerve (ChainLeaves n I))
    (q : Y ⟶ nerve (ChainLeaves n I))
    (hl : ∀ x i, ∃ a, LastLift p x i a)
    (F : nerveFiber q (lastObj n I) ⟶ ∏ᶜ fun i : I ↦ nerveFiber q (leaf n i))
    (hF : categoricalEquivalences F)
    (ht : ∀ i, IsFiberTransport q (legArrow n i) (F ≫ Pi.π _ i))
    (hR : ∀ (y z : Y _⦋0⦌) (w : I → Y _⦋0⦌) (e : ∀ i, Edge z (w i))
      (M : ChainLeaves n I), (M ⟶ lastObj n I) → M ≠ lastObj n I →
      q.app (op ⦋0⦌) y = ComposableArrows.mk₀ M →
      q.app (op ⦋0⦌) z = ComposableArrows.mk₀ (lastObj n I) →
      (∀ i, IsCocartesianLift q (e i) (legArrow n i)) →
      HasSimplicialHomotopyInverse (Pi.lift fun i ↦ rightMappingSpacePostcompose y (e i)))
    (Q : (X ⟶ Y) → Prop) (hQ : ∀ f, f ≫ q = p →
      (Q f ↔ ∀ x i a, LastLift p x i a → IsCocartesianEdge q (a ≫ f))) :
    ∃ R : (mapsOverSubcomplex p q Q : SSet.{u}) ⟶
        overMappingSpace (Over.mk ((fullSubcategory X (away p)).ι ≫ p)) (Over.mk q),
      R ≫ pullback.fst _ _ = mapsOverInclusion p q Q ≫ (pre (fullSubcategory X (away p)).ι).app Y ∧
      trivialKanFibrations R := by
  classical
  have : Quiver.IsThin (ChainLeaves n I) := isThin_join _ _
  have : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have hq := categoricalOverChain q
  have h (a : OutsideVertex (away p) → I → ((Δ[1] : SSet.{u}) ⟶ X))
      (ha : ∀ x i, LastLift p x i (a x i)) :
      ComputesRightKanExtensions (away p) q p q (I := fun _ ↦ I) a :=
    computesLast (legArrow n) a
      (fun x ↦ lastFamily x _ (fun i ↦ (ha x i).1) (fun i ↦ (ha x i).2.1)
        (fun i ↦ (ha x i).2.2))
      (fun x ↦ ComposableArrows.ext₀ (Classical.byContradiction fun hn ↦
        x.property (by rwa [vertexAt_zero])))
      (fun x i ↦ (ha x i).2.1) F hF ht hR
  choose a ha using hl
  refine (h a ha).exists_trivialKanFibrations hq fun f hf ↦ (hQ f hf).trans
    ⟨fun H x i ↦ H x i _ (ha x i), fun H x i e he ↦ ?_⟩
  have hK := ((h a ha).isPointwiseRelativeRightKanExtension_iff hq hf).2 H
  let b := fun y j ↦ if y = x ∧ j = i then e else a y j
  have hb (y j) : LastLift p y j (b y j) := by
    unfold b
    split
    · next hxy => obtain ⟨rfl, rfl⟩ := hxy; exact he
    · exact ha y j
  simpa [b] using
    (((h b hb).isPointwiseRelativeRightKanExtension_iff hq hf).1 hK x i)

open HigherToposTheory.PresentableFibrations (strictFiber)

/-- Pass the given cylinders through the pullback square, keeping their common source.
The two fiber identifications conjugate the original product comparison. -/
private theorem transportLast {n : ℕ} {I : Type u} {Y Z L : SSet.{u}}
    {q : Y ⟶ nerve (ChainLeaves n I)} {t : Z ⟶ L} {k : Z ⟶ Y}
    {b : L ⟶ nerve (ChainLeaves n I)} (sq : IsPullback k t q b)
    (hco : ∀ e, IsCocartesianEdge t e → IsCocartesianEdge q (e ≫ k))
    {v : L _⦋0⦌} {w : I → L _⦋0⦌}
    (hv : b.app (op ⦋0⦌) v = ComposableArrows.mk₀ (lastObj n I))
    (hw : ∀ i, b.app (op ⦋0⦌) (w i) = ComposableArrows.mk₀ (leaf n i))
    {G : ∀ i, strictFiber t v ⟶ strictFiber t (w i)}
    (hG : categoricalEquivalences (Pi.lift G))
    (ht : ∀ i, ∃ g H, IsEdgeTransport t g (G i) H) :
    ∃ F : nerveFiber q (lastObj n I) ⟶ ∏ᶜ fun i : I ↦ nerveFiber q (leaf n i),
      categoricalEquivalences F ∧ ∀ i, IsFiberTransport q (legArrow n i) (F ≫ Pi.π _ i) := by
  have : Quiver.IsThin (ChainLeaves n I) := isThin_join _ _
  obtain ⟨a, ha⟩ := exists_fiber_iso_of_isPullback sq hv
  choose c hc using fun i ↦ exists_fiber_iso_of_isPullback sq (hw i)
  let F := a.inv ≫ Pi.lift G ≫ Limits.Pi.map fun i ↦ (c i).hom
  refine ⟨F, categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hG (categoricalEquivalences.of_isIso _)), fun i ↦ ?_⟩
  obtain ⟨g, H, hH⟩ := ht i
  have ha' : a.inv ≫ pullback.fst _ _ ≫ k = pullback.fst _ _ := by rw [← ha, Iso.inv_hom_id_assoc]
  refine ⟨a.inv ▷ _ ≫ H ≫ k, ?_, ?_, ?_, fun x ↦ ?_⟩
  · rw [ι₀_comp_assoc, reassoc_of% hH.ι₀_comp, ha']
  · rw [ι₁_comp_assoc, reassoc_of% hH.ι₁_comp]
    simp only [F, Category.assoc, Limits.Pi.map_π_assoc, Limits.Pi.lift_comp_π_assoc, hc]
  · rw [Category.assoc, Category.assoc, sq.w, reassoc_of% hH.comp_eq,
      CartesianMonoidalCategory.whiskerRight_snd_assoc, SSet.yonedaEquiv_symm_comp]
    obtain ⟨f, hf⟩ := exists_edgeOver (p := b) g hv (hw i)
    rw [Subsingleton.elim f (legArrow n i)] at hf
    rw [hf]
  · rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp, ← Category.assoc]
    exact hco _ (hH.isCocartesianEdge _)

private abbrev disc (I : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj I
private noncomputable abbrev base (n : ℕ) (I : Type u) := simplicialJoin (Δ[n] : SSet.{u}) (disc I)
private noncomputable def chainIso (n : ℕ) (I : Type u) :
    base n I ≅ nerve (ChainLeaves n I) :=
  simplicialJoinBifunctor.mapIso (Iso.prod (stdSimplex.isoNerve n)
    (HigherAlgebra.SimplicialSet.constIso I)) ≪≫
    (LeanFormalizations.Quasicategories.nerveJoinIso _ _).symm

private theorem leftImage (n : ℕ) (I : Type u) (j : Fin (n + 1)) :
    (chainIso n I).hom.app (op ⦋0⦌) ((simplicialJoinInl _ (disc I)).app _
      (stdSimplex.obj₀Equiv.symm j)) = nerveVertex (Join.left ⟨j⟩ : ChainLeaves n I) := by
  have h : simplicialJoinInl _ (disc I) ≫ (chainIso n I).hom =
      (stdSimplex.isoNerve n).hom ≫ nerveMap (Join.inclLeft _ (Discrete I)) := by
    let f := (stdSimplex.isoNerve.{u} n).hom
    let g := (HigherAlgebra.SimplicialSet.constIso I).hom
    let c := (LeanFormalizations.Quasicategories.nerveJoinIso (ULift.{u} (Fin (n+1))) (Discrete I)).inv
    have h₁ := simplicialJoinInl_naturality f g
    have h₂ := LeanFormalizations.Quasicategories.nerveJoinIso_inl (ULift.{u} (Fin (n+1))) (Discrete I)
    exact (Category.assoc _ _ c).symm.trans ((congrArg (· ≫ c) h₁).trans
      ((Category.assoc _ _ c).trans (congrArg ((stdSimplex.isoNerve n).hom ≫ ·) h₂)))
  exact (ConcreteCategory.congr_hom (congr_app h _) _).trans (ComposableArrows.ext₀ rfl)

private theorem rightImage (n : ℕ) {I : Type u} (i : I) :
    (chainIso n I).hom.app (op ⦋0⦌)
      ((simplicialJoinInr (Δ[n] : SSet.{u}) (disc I)).app _ i) = nerveVertex (leaf n i) := by
  have h : simplicialJoinInr _ (disc I) ≫ (chainIso n I).hom =
      (HigherAlgebra.SimplicialSet.constIso I).hom ≫ nerveMap (Join.inclRight _ (Discrete I)) := by
    let f := (stdSimplex.isoNerve.{u} n).hom
    let g := (HigherAlgebra.SimplicialSet.constIso I).hom
    let c := (LeanFormalizations.Quasicategories.nerveJoinIso (ULift.{u} (Fin (n+1))) (Discrete I)).inv
    have h₁ := simplicialJoinInr_naturality f g
    have h₂ := LeanFormalizations.Quasicategories.nerveJoinIso_inr (ULift.{u} (Fin (n+1))) (Discrete I)
    exact (Category.assoc _ _ c).symm.trans ((congrArg (· ≫ c) h₁).trans
      ((Category.assoc _ _ c).trans (congrArg ((HigherAlgebra.SimplicialSet.constIso I).hom ≫ ·) h₂)))
  exact (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) i).trans (ComposableArrows.ext₀ rfl)

private noncomputable abbrev coneIn (n : ℕ) (I : Type u) :
    simplicialLeftCone (disc I) ⟶ base n I :=
  simplicialJoinBifunctor.map
    ((SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ Δ[n]) ×ₘ 𝟙 (disc I))

private noncomputable abbrev coneBase (n : ℕ) (I : Type u) :=
  coneIn n I ≫ (chainIso n I).hom

private theorem conePointImage (n : ℕ) (I : Type u) :
    (coneBase n I).app (op ⦋0⦌) (simplicialLeftConeVertex (disc I)) =
      nerveVertex (lastObj n I) := by
  have h : simplicialLeftConePoint.app _ ≫ coneBase n I =
      SSet.const (nerveVertex (lastObj n I)) := by
    change simplicialJoinInl _ _ ≫ coneIn n I ≫ _ = _
    have h := simplicialJoinInl_naturality
      (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ Δ[n]) (𝟙 (disc I))
    rw [SSet.const_comp] at h
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (chainIso n I).hom) h).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (leftImage n I (Fin.last n)))))
  exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv h).trans
    (SSet.yonedaEquiv_const _))

private theorem coneLeafImage (n : ℕ) {I : Type u} (i : I) :
    (coneBase n I).app (op ⦋0⦌) ((simplicialLeftConeDiagram.app (disc I)).app _ i) =
      nerveVertex (leaf n i) := by
  have h : simplicialLeftConeDiagram.app _ ≫ coneIn n I = simplicialJoinInr _ _ := by
    change simplicialJoinInr _ _ ≫ coneIn n I = _
    exact (simplicialJoinInr_naturality
      (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ Δ[n]) (𝟙 (disc I))).trans
        (Category.id_comp _)
  exact (congrArg ((chainIso n I).hom.app (op ⦋0⦌)) (ConcreteCategory.congr_hom
    (congr_app h _) i)).trans (rightImage n i)

private theorem coneCases {I : Type u} (x : (simplicialLeftCone (disc I)) _⦋0⦌) :
    x = simplicialLeftConeVertex (disc I) ∨
    ∃ i : I, x = (simplicialLeftConeDiagram.app (disc I)).app (op ⦋0⦌) i := by
  rcases simplicialJoin_vertex_mem_range _ _ x with ⟨a, rfl⟩ | ⟨i, rfl⟩
  · left
    have h : SSet.const a = (𝟙 (Δ[0] : SSet.{u})) := stdSimplex.isTerminalObj₀.hom_ext _ _
    have w := SSet.const_comp (X := (Δ[0] : SSet.{u})) a (simplicialLeftConePoint.app (disc I))
    rw [h, Category.id_comp] at w
    exact (congrArg SSet.yonedaEquiv w |>.trans (SSet.yonedaEquiv_const _)).symm
  · exact Or.inr ⟨i, rfl⟩

private theorem coneRetract (n : ℕ) (I : Type u) :
    ∃ r, coneBase n I ≫ r = 𝟙 _ := by
  let a := stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})
  let b : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))
  refine ⟨(chainIso n I).inv ≫ simplicialJoinBifunctor.map (a ×ₘ 𝟙 (disc I)), ?_⟩
  rw [coneBase, Category.assoc]
  refine (congrArg (coneIn n I ≫ ·) ((chainIso n I).hom_inv_id_assoc (simplicialJoinBifunctor.map (a ×ₘ 𝟙 (disc I))))).trans ?_
  exact (simplicialJoinBifunctor.map_comp (b ×ₘ 𝟙 (disc I)) (a ×ₘ 𝟙 (disc I))).symm.trans
    ((congrArg simplicialJoinBifunctor.map
      (show (b ×ₘ 𝟙 (disc I)) ≫ (a ×ₘ 𝟙 (disc I)) = 𝟙 _ from
        Prod.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) (Category.id_comp _))).trans
      (simplicialJoinBifunctor.map_id _))

private theorem coneClosed {n m : ℕ} {I : Type u} (c : (Δ[m] : SSet.{u}) ⟶ nerve (ChainLeaves n I))
    (z : (simplicialLeftCone (disc I)) _⦋0⦌)
    (hz : c.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = (coneBase n I).app _ z) :
    SSet.yonedaEquiv c ∈ (Subcomplex.range (coneBase n I)).obj (op ⦋m⦌) := by
  have : Quiver.IsThin (ChainLeaves n I) := isThin_join _ _
  obtain ⟨r, hr⟩ := coneRetract n I
  have hc : c ≫ r ≫ coneBase n I = c := by
    apply HigherAlgebra.Pointed.nerve_thin_hom_ext
    intro x
    have a := fromZero c x
    rw [hz] at a
    obtain ⟨v, hv⟩ : ∃ v, (coneBase n I).app (op ⦋0⦌) v = c.app (op ⦋0⦌) x := by
      have leafCase (i : I) (h : (c.app (op ⦋0⦌) x).obj 0 = leaf n i) :
          ∃ v, (coneBase n I).app (op ⦋0⦌) v = c.app (op ⦋0⦌) x :=
        ⟨_, (coneLeafImage n i).trans (ComposableArrows.ext₀ h.symm)⟩
      rcases coneCases z with rfl | ⟨i, rfl⟩
      · rw [conePointImage] at a
        by_cases h : (c.app (op ⦋0⦌) x).obj 0 = lastObj n I
        · exact ⟨_, (conePointImage n I).trans (ComposableArrows.ext₀ h.symm)⟩
        obtain ⟨i, hi⟩ := afterLast a.some h
        exact leafCase i hi
      · rw [coneLeafImage] at a
        exact leafCase i (afterLeaf a.some)
    have e := ConcreteCategory.congr_hom (congr_app
      ((Category.assoc _ _ (coneBase n I)).symm.trans
        ((congrArg (· ≫ coneBase n I) hr).trans (Category.id_comp _))) (op ⦋0⦌)) v
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ← hv]
    exact e
  exact ⟨SSet.yonedaEquiv (c ≫ r), (SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans hc))⟩

private theorem coneCocartesian {n : ℕ} {I : Type u} {X Z : SSet.{u}}
    {p : X ⟶ nerve (ChainLeaves n I)} {t : Z ⟶ simplicialLeftCone (disc I)} {k : Z ⟶ X}
    (sq : IsPullback k t p (coneBase n I)) (e : (Δ[1] : SSet.{u}) ⟶ Z) :
    IsCocartesianEdge t e ↔ IsCocartesianEdge p (e ≫ k) := by
  refine ⟨fun he ↦ ?_, fun he ↦ (isCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback sq e
      ((isCocartesianEdge_iff_shared _ _).1 he))⟩
  obtain ⟨r, hr⟩ := coneRetract n I
  have : Mono (coneBase n I) := mono_of_mono_fac hr
  let j := Subcomplex.toRange (coneBase n I)
  have : IsIso j := inferInstanceAs (IsIso (Subcomplex.toRange (coneBase n I)))
  have s : IsPullback (coneBase n I) j (𝟙 _) (Subcomplex.range (coneBase n I)).ι :=
    IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans (Subcomplex.toRange_ι _).symm⟩
  have sq' := sq.paste_vert s
  rw [Category.comp_id] at sq'
  have h : IsPullback (𝟙 Z) (t ≫ j) t (inv j) := IsPullback.of_horiz_isIso ⟨by simp⟩
  refine HigherAlgebra.Fibrations.isCocartesianEdge_comp_of_isPullback sq' ?_
    fun m c hc ↦ coneClosed c _ hc
  exact (isCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback h e
      ((isCocartesianEdge_iff_shared _ _).1 (by rwa [Category.comp_id])))

private theorem coneLeg (n : ℕ) {I : Type u} (i : I) :
    ∃ a : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone (disc I),
      a.app _ (stdSimplex.obj₀Equiv.symm 0) = simplicialLeftConeVertex (disc I) ∧
      a.app _ (stdSimplex.obj₀Equiv.symm 1) = (simplicialLeftConeDiagram.app (disc I)).app _ i ∧
      a ≫ coneBase n I = nerveEdge (legArrow n i) := by
  have : Quiver.IsThin (ChainLeaves n I) := isThin_join _ _
  obtain ⟨a, h₀, h₁, -⟩ := HigherAlgebra.SimplicialSet.exists_universal_edges I
  refine ⟨a i, h₀ i, h₁ i, ?_⟩
  obtain ⟨g, hg⟩ := HigherAlgebra.Quasicategories.exists_edge_eq (a i)
  obtain ⟨f, hf⟩ := exists_edgeOver (p := coneBase n I) g
    ((congrArg ((coneBase n I).app _) (h₀ i)).trans (conePointImage n I))
    ((congrArg ((coneBase n I).app _) (h₁ i)).trans (coneLeafImage n i))
  rw [Subsingleton.elim f (legArrow n i)] at hf
  exact (congrArg (· ≫ coneBase n I) hg.symm).trans ((SSet.yonedaEquiv_symm_comp _ _).trans
    (congrArg SSet.yonedaEquiv.symm hf))

private theorem liftLast {n : ℕ} {I : Type u} {X Z : SSet.{u}}
    {p : X ⟶ nerve (ChainLeaves n I)} {t : Z ⟶ simplicialLeftCone (disc I)} {k : Z ⟶ X}
    (sq : IsPullback k t p (coneBase n I)) (ht : IsCocartesianFibration t)
    (x : OutsideVertex (away p)) (i : I) : ∃ e, LastLift p x i e := by
  obtain ⟨b, h₀, -, hb⟩ := coneLeg n i
  have hx : p.app (op ⦋0⦌) x.val = nerveVertex (lastObj n I) :=
    ComposableArrows.ext₀ (Classical.byContradiction fun h ↦ x.property (by rwa [vertexAt_zero]))
  have w : SSet.const x.val ≫ p = (stdSimplex.δ 1 ≫ b) ≫ coneBase n I := by
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.const_comp, h₀, SSet.const_comp,
      conePointImage, hx]
  obtain ⟨a, ha, ha', hca⟩ := ((isCocartesianFibration_iff_exists_isCocartesianEdge t).1 ht).2
    b (sq.lift _ _ w) (sq.lift_snd _ _ _)
  refine ⟨a ≫ k, ?_, ?_, (coneCocartesian sq _).1 hca⟩
  · rw [← Category.assoc, ha, sq.lift_fst]
  · rw [Category.assoc, sq.w, ← Category.assoc, ha', hb]

private theorem overIdentity {C : Type u} [SmallCategory C] [Quiver.IsThin C]
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {p : X ⟶ nerve C} (q : Y ⟶ nerve C) (f : X ⟶ Y) {x y : X _⦋0⦌} (e : Edge x y)
    (hc : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge))
    (h : (p.app (op ⦋0⦌) x).obj 0 = (p.app (op ⦋0⦌) y).obj 0) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge ≫ f) := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 ‹_›
  have : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 ‹_›
  let M := (p.app (op ⦋0⦌) x).obj 0
  obtain ⟨g, hg⟩ := exists_edgeOver (p := p) e (M := M) (N := M)
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ h.symm)
  rw [Subsingleton.elim g (𝟙 M)] at hg
  obtain ⟨inv⟩ := nonempty_invStruct_of_isCocartesianEdge e hc
    ⟨(Edge.InvStruct.invStructId (X := nerve C) (ComposableArrows.mk₀ M : (nerve C) _⦋0⦌)).ofEq
      ((nerve.σ₀_mk₀_eq M).trans hg.symm)⟩
  rw [SSet.yonedaEquiv_symm_comp]
  exact (isCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct q _
      ⟨(inv.map f).ofEq (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm⟩)

private theorem testLast {n : ℕ} {I : Type u} {X Y Z : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory]
    {p : X ⟶ nerve (ChainLeaves n I)} {t : Z ⟶ simplicialLeftCone (disc I)} {k : Z ⟶ X}
    (sq : IsPullback k t p (coneBase n I)) (q : Y ⟶ nerve (ChainLeaves n I)) (f : X ⟶ Y) :
    (∀ a : (Δ[1] : SSet.{u}) ⟶ Z, IsCocartesianEdge t a → IsCocartesianEdge q (a ≫ k ≫ f)) ↔
      ∀ x i a, LastLift p x i a → IsCocartesianEdge q (a ≫ f) := by
  have : Quiver.IsThin (ChainLeaves n I) := isThin_join _ _
  constructor
  · intro H x i a ha
    obtain ⟨b, -, -, hb⟩ := coneLeg n i
    let w := ha.2.1.trans hb.symm
    have h := H (sq.lift _ _ w) ((coneCocartesian sq _).2 (by rw [sq.lift_fst]; exact ha.2.2))
    rwa [← Category.assoc, sq.lift_fst] at h
  · intro H a ha
    have h := (coneCocartesian sq _).1 ha
    rw [← Category.assoc]
    obtain ⟨d, hd⟩ := HigherAlgebra.Quasicategories.exists_edge_eq (a ≫ k)
    let x := (a ≫ k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    let y := (a ≫ k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
    let M := (p.app (op ⦋0⦌) x).obj 0
    let N := (p.app (op ⦋0⦌) y).obj 0
    obtain ⟨g, hg⟩ := exists_edgeOver (p := p) d (M := M) (N := N)
      (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
    by_cases eq : M = N
    · exact hd ▸ overIdentity q f d (hd.symm ▸ h) eq
    have hx : M = lastObj n I := by
      let z := (a ≫ t).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
      have hz : p.app (op ⦋0⦌) x = (coneBase n I).app (op ⦋0⦌) z :=
        ConcreteCategory.congr_hom (congr_app sq.w _) (a.app _ (stdSimplex.obj₀Equiv.symm 0))
      rcases coneCases z with h₀ | ⟨i, hi⟩
      · rw [h₀, conePointImage] at hz
        exact congrArg (fun u ↦ u.obj 0) hz
      · rw [hi, coneLeafImage] at hz
        have hm : M = leaf n i := congrArg (fun u ↦ u.obj 0) hz
        exact (eq (hm.trans (afterLeaf (eqToHom hm.symm ≫ g)).symm)).elim
    obtain ⟨i, hi⟩ := afterLast (eqToHom hx.symm ≫ g) (fun e ↦ eq (hx.trans e.symm))
    let v : OutsideVertex (away p) := ⟨x, by rw [vertexAt_zero]; exact fun h ↦ h hx⟩
    refine H v i _ ⟨by rw [stdSimplex.δ_one_eq_const, SSet.const_comp], ?_, h⟩
    obtain ⟨g', hg'⟩ := exists_edgeOver (p := p) d (M := lastObj n I) (N := leaf n i)
      (ComposableArrows.ext₀ hx) (ComposableArrows.ext₀ hi)
    rw [Subsingleton.elim g' (legArrow n i)] at hg'
    exact (congrArg (· ≫ p) hd.symm).trans ((SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg SSet.yonedaEquiv.symm hg'))


private def Keeps {L B X Y : SSet.{u}} (p : X ⟶ B) (q : Y ⟶ B) (l : L ⟶ B) (f : X ⟶ Y) :=
  ∃ r : pullback p l ⟶ pullback q l,
    r ≫ pullback.fst q l = pullback.fst p l ≫ f ∧
    r ≫ pullback.snd q l = pullback.snd p l ∧
    ∀ e, IsCocartesianEdge (pullback.snd p l) e →
      IsCocartesianEdge (pullback.snd q l) (e ≫ r)

private theorem coneSquare {n : ℕ} {I : Type u} {X : SSet.{u}} (p : X ⟶ base n I) :
    IsPullback (pullback.fst p (coneIn n I)) (pullback.snd p (coneIn n I))
      (p ≫ (chainIso n I).hom) (coneBase n I) := by
  have h : IsPullback (coneIn n I) (𝟙 _) (chainIso n I).hom (coneBase n I) :=
    IsPullback.of_vert_isIso ⟨(Category.id_comp _).symm⟩
  have h' := (IsPullback.of_hasPullback p (coneIn n I)).paste_vert h
  rw [Category.comp_id] at h'
  exact h'

private theorem keepsIff {n : ℕ} {I : Type u} {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ base n I) (q : Y ⟶ base n I) (f : X ⟶ Y) (hf : f ≫ q = p) :
    Keeps p q (coneIn n I) f ↔ ∀ x i a, LastLift (p ≫ (chainIso n I).hom) x i a →
      IsCocartesianEdge (q ≫ (chainIso n I).hom) (a ≫ f) := by
  rw [← testLast (coneSquare p) _ f]
  constructor
  · rintro ⟨r, hr, -, hc⟩ a ha
    rw [← hr, ← Category.assoc]
    exact (coneCocartesian (coneSquare q) _).1 (hc a ha)
  · intro h
    have w : (pullback.fst p (coneIn n I) ≫ f) ≫ q = pullback.snd p (coneIn n I) ≫ coneIn n I := by
      rw [Category.assoc, hf, pullback.condition]
    refine ⟨pullback.lift _ _ w, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, fun a ha ↦
      (coneCocartesian (coneSquare q) _).2 ?_⟩
    rw [Category.assoc, pullback.lift_fst]
    exact h a ha

private def ProductAt {I : Type u} {X : SSet.{u}} (p : X ⟶ simplicialLeftCone (disc I)) : Prop :=
  let v := simplicialLeftConeVertex (disc I)
  let w (s : I) := (simplicialLeftConeDiagram.app (disc I)).app (op ⦋0⦌) s
  IsCocartesianFibration p ∧
    ∃ T : ∀ s, strictFiber p v ⟶ strictFiber p (w s),
      (∀ s, ∃ g H, IsEdgeTransport p g (T s) H) ∧ categoricalEquivalences (Pi.lift T)

private def Earlier {n : ℕ} {I : Type u} {Y : SSet.{u}} [Y.Quasicategory] (q : Y ⟶ base n I) :=
  let S := disc I
  let l := coneIn n I
  let v := simplicialLeftConeVertex S
  let leg (s : I) := (simplicialLeftConeDiagram.app S).app (op ⦋0⦌) s
  ∀ (i : Fin (n + 1)) (y z : Y _⦋0⦌) (t : I → Y _⦋0⦌) (e : ∀ s, Edge z (t s)),
    i < Fin.last n →
    q.app (op ⦋0⦌) y =
      (simplicialJoinInl (Δ[n] : SSet.{u}) S).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) →
    q.app (op ⦋0⦌) z = l.app (op ⦋0⦌) v →
    (∀ s, ∃ a : (Δ[1] : SSet.{u}) ⟶ pullback q l,
      a ≫ pullback.fst q l = SSet.yonedaEquiv.symm (e s).edge ∧
      (a ≫ pullback.snd q l).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v ∧
      (a ≫ pullback.snd q l).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = leg s ∧
      IsCocartesianEdge (pullback.snd q l) a) →
    ∃ φ : LeanFormalizations.Quasicategories.rightMappingSpace y z ⟶
        ∏ᶜ fun s ↦ LeanFormalizations.Quasicategories.rightMappingSpace y (t s),
      (∀ s, φ ≫ Pi.π _ s = rightMappingSpacePostcompose y (e s)) ∧
      HasSimplicialHomotopyInverse φ

private def Preserves {Z L Y B : SSet.{u}} (t : Z ⟶ L) (q : Y ⟶ B) (f : Z ⟶ Y) :=
  ∀ a : (Δ[1] : SSet.{u}) ⟶ Z, IsCocartesianEdge t a → IsCocartesianEdge q (a ≫ f)

private theorem projectedRestriction {n : ℕ} {I : Type u} {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ base n I) (q : Y ⟶ base n I)
    {Z : SSet.{u}} {t : Z ⟶ simplicialLeftCone (disc I)} {k : Z ⟶ X}
    (sk : IsPullback k t (p ≫ (chainIso n I).hom) (coneBase n I))
    (hp : IsCocartesianFibration t)
    (hq : ProductAt (pullback.snd q (coneIn n I))) (hR : Earlier q) :
    let P := p ≫ (chainIso n I).hom
    let Q := q ≫ (chainIso n I).hom
    let D := fullSubcategory X (away P)
    ∃ R : (mapsOverSubcomplex P Q (fun f ↦ Preserves t (q ≫ (chainIso n I).hom) (k ≫ f)) : SSet.{u}) ⟶
        overMappingSpace (Over.mk (D.ι ≫ P)) (Over.mk Q),
      R ≫ pullback.fst _ _ = mapsOverInclusion P Q (fun f ↦ Preserves t (q ≫ (chainIso n I).hom) (k ≫ f)) ≫ (pre D.ι).app Y ∧
      trivialKanFibrations R := by
  intro P Q D
  obtain ⟨-, G, ht, hG⟩ := hq
  obtain ⟨F, hF, hT⟩ := transportLast (coneSquare q) (fun e ↦ (coneCocartesian (coneSquare q) e).1)
    (conePointImage n I) (coneLeafImage n) hG ht
  refine lastRestriction P Q (liftLast sk hp) F hF hT ?_ _ fun f _ ↦
    testLast sk _ f
  intro y z w e M a hM hy hz he
  have inj := (ConcreteCategory.bijective_of_isIso ((chainIso n I).hom.app (op ⦋0⦌))).1
  cases M with
  | right i => exact (Join.false_of_right_to_left a).elim
  | left j =>
    have hj : j.down < Fin.last n := lt_of_le_of_ne (Fin.le_last _)
      fun h ↦ hM (congrArg Join.left (ULift.down_injective h))
    obtain ⟨φ, hφ, h⟩ := hR j.down y z w e hj (inj (hy.trans (leftImage n I j.down).symm))
      (inj (hz.trans (conePointImage n I).symm)) (fun i ↦ by
        obtain ⟨b, h₀, h₁, hb⟩ := coneLeg (I := I) n i
        have eq : SSet.yonedaEquiv.symm (e i).edge ≫ Q = b ≫ coneBase n I := by
          rw [SSet.yonedaEquiv_symm_comp, (he i).1, hb]
          rfl
        let sq := coneSquare q
        refine ⟨sq.lift _ _ eq, sq.lift_fst _ _ _, ?_, ?_, (coneCocartesian sq _).2 ?_⟩
        · rw [sq.lift_snd]; exact h₀
        · rw [sq.lift_snd]; exact h₁
        · rw [sq.lift_fst]; exact (he i).2)
    have eq : φ = Pi.lift (fun i ↦ rightMappingSpacePostcompose y (e i)) :=
      Pi.hom_ext _ _ fun i ↦ by rw [Pi.lift_comp_π, hφ]
    rwa [← eq]

private theorem oppositeRestriction {n : ℕ} {I : Type u} {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ base n I) (q : Y ⟶ base n I)
    {Z : SSet.{u}} {t : Z ⟶ simplicialLeftCone (disc I)} {k : Z ⟶ X}
    (sk : IsPullback k t (p ≫ (chainIso n I).hom) (coneBase n I))
    (hp : IsCocartesianFibration t)
    (hq : ProductAt (pullback.snd q (coneIn n I))) (hR : Earlier q) :
    let D := fullSubcategory X (away (p ≫ (chainIso n I).hom))
    ∃ R : (mapsOverSubcomplex p q (fun f ↦ Preserves t (q ≫ (chainIso n I).hom) (k ≫ f)) : SSet.{u}) ⟶
        overMappingSpace (Over.mk (D.ι ≫ p)) (Over.mk q),
      R ≫ pullback.fst _ _ = mapsOverInclusion p q (fun f ↦ Preserves t (q ≫ (chainIso n I).hom) (k ≫ f)) ≫ (pre D.ι).app Y ∧
      trivialKanFibrations R := by
  intro D
  let b := (chainIso n I).hom
  have sq : IsPullback (𝟙 Y) q (q ≫ b) b := IsPullback.of_horiz_isIso ⟨Category.id_comp _⟩
  let K := fun (f : X ⟶ Y) ↦ Preserves t (q ≫ (chainIso n I).hom) (k ≫ f)
  obtain ⟨e, he⟩ := exists_mapsOverSubcomplex_iso_of_isPullback sq (rfl : p ≫ b = p ≫ b)
    (Q := K) (Q' := K) (fun f _ ↦ by rw [Category.comp_id])
  obtain ⟨d, hd⟩ := exists_overMappingSpace_iso_of_isPullback sq (Category.assoc D.ι p b)
  obtain ⟨R, hR', h⟩ := projectedRestriction p q sk hp hq hR
  refine ⟨e.hom ≫ R ≫ d.inv, ?_, ?_⟩
  · rw [CategoryTheory.Functor.map_id, Category.comp_id] at hd he
    dsimp only [Over.mk_left, Over.mk_hom] at hR' ⊢
    rw [Category.assoc, Category.assoc, ← hd, Iso.inv_hom_id_assoc, hR', ← Category.assoc, he]
  · rw [trivialKanFibrations_eq_rlp_monomorphisms] at h ⊢
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _)
      (MorphismProperty.comp_mem _ _ _ h (MorphismProperty.of_isIso _ _))


open LeanFormalizations.Quasicategories (sectionSpace functionSpaceDiagramPoint)

section Gluing
variable {S X Y Z : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
  {A B C D : X.Subcomplex}

private noncomputable abbrev restrict (p : X ⟶ S) (q : Y ⟶ S) (h : A ≤ B) :=
  sectionSpaceRestrictTo q (Subcomplex.homOfLE h)
    (show Subcomplex.homOfLE h ≫ B.ι ≫ p = A.ι ≫ p by rw [← Category.assoc, Subcomplex.homOfLE_ι])

private theorem restrictComp (p : X ⟶ S) (q : Y ⟶ S) (h : A ≤ B) (k : B ≤ C) :
    restrict p q k ≫ restrict p q h = restrict p q (h.trans k) := by
  unfold restrict
  rw [sectionSpaceRestrictTo_comp]
  exact sectionSpaceRestrictTo_congr _ (Subcomplex.homOfLE_comp h k) _ _

private theorem glue (p : X ⟶ S) (q : Y ⟶ S) (h : A ⊓ B = C) (k : A ⊔ B = D) :
    IsPullback (restrict p q (show A ≤ D by rw [← k]; exact le_sup_left))
      (restrict p q (show B ≤ D by rw [← k]; exact le_sup_right))
      (restrict p q (show C ≤ A by rw [← h]; exact inf_le_left))
      (restrict p q (show C ≤ B by rw [← h]; exact inf_le_right)) := by
  subst C D
  let a := Subcomplex.homOfLE (show A ⊓ B ≤ A from inf_le_left)
  let b := Subcomplex.homOfLE (show A ⊓ B ≤ B from inf_le_right)
  have w : CommSq a b A.ι B.ι := ⟨(Subcomplex.homOfLE_ι _).trans (Subcomplex.homOfLE_ι _).symm⟩
  have u : Subcomplex.range A.ι ⊔ Subcomplex.range B.ι = A ⊔ B := by ext; simp
  have v : Subcomplex.range A.ι ⊓ Subcomplex.range B.ι = Subcomplex.range (a ≫ A.ι) := by
    rw [Subcomplex.homOfLE_ι]; ext; simp
  have po := Subcomplex.isPushout_of_range_sup_inf w u v
  exact isPullback_sectionSpaceRestrictTo_of_isPushout po q
    (by rw [← Category.assoc, Subcomplex.lift_ι]) (by rw [← Category.assoc, Subcomplex.lift_ι])
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι]) (by rw [← Category.assoc, Subcomplex.homOfLE_ι])

private theorem cancelTriv {E F G : SSet.{u}} {r : E ⟶ F} {s : F ⟶ G}
    (hr : categoricalFibrations r) (hs : trivialKanFibrations s)
    (h : trivialKanFibrations (r ≫ s)) : trivialKanFibrations r := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms, ← categoricalFibrations_inf_categoricalEquivalences]
    at hs h ⊢
  exact ⟨hr, categoricalEquivalences.of_postcomp _ _ hs.2 h.2⟩

variable {k : Z ⟶ X} (W : (sectionSpace q (k ≫ p)).Subcomplex)

private noncomputable abbrev toCone (q : Y ⟶ S) (p : X ⟶ S) (h : Subcomplex.range k ≤ A) :=
  sectionSpaceRestrictTo q (Subcomplex.lift k h)
    (show Subcomplex.lift k h ≫ A.ι ≫ p = k ≫ p by rw [← Category.assoc, Subcomplex.lift_ι])

private noncomputable abbrev zone (h : Subcomplex.range k ≤ A) := W.preimage (toCone q p h)

private theorem zoneEq (h : Subcomplex.range k ≤ A) (i : A ≤ B) :
    zone W (h.trans i) = (zone W h).preimage (restrict p q i) := by
  have e : restrict p q i ≫ toCone q p h = toCone q p (h.trans i) := by
    unfold restrict toCone
    rw [sectionSpaceRestrictTo_comp]
    refine sectionSpaceRestrictTo_congr _ ?_ _ _
    rw [← cancel_mono B.ι, Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι, Subcomplex.lift_ι]
  rw [zone, ← e, Subcomplex.preimage_comp]

private theorem markedSquare (h : Subcomplex.range k ≤ A) (i : A ≤ B) :
    ∃ r : (zone W (h.trans i) : SSet.{u}) ⟶ (zone W h : SSet.{u}),
      IsPullback r (zone W (h.trans i)).ι (zone W h).ι (restrict p q i) := by
  rw [zoneEq W h i]
  exact ⟨_, Subcomplex.isPullback_fromPreimage _ _⟩

private def Good (h : Subcomplex.range k ≤ A) (i : D ≤ A) : Prop :=
  trivialKanFibrations ((zone W h).ι ≫ restrict p q i)


/-- Adjoining a face to the opposite face. Their intersection is the part of the new
face away from the last vertex, so the only preservation condition comes from the new face. -/
private theorem firstUnion (h : Subcomplex.range k ≤ B)
    (hg : Good W h (show A ⊓ B ≤ B from inf_le_right)) :
    Good W (h.trans (le_sup_right : B ≤ A ⊔ B)) (le_sup_left : A ≤ A ⊔ B) := by
  obtain ⟨r, hr⟩ := markedSquare W h (le_sup_right : B ≤ A ⊔ B)
  have s := (hr.paste_vert (glue p q (A := A) (B := B) rfl rfl).flip)
  unfold Good at hg ⊢
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hg ⊢
  exact MorphismProperty.of_isPullback s hg

private theorem attachUnion {U V : X.Subcomplex} (hq : categoricalFibrations q)
    (ha : Subcomplex.range k ≤ A) (hb : Subcomplex.range k ≤ B) (hu : U ≤ A)
    (hv : V ≤ A ⊓ B) (ga : Good W ha hu) (gb : Good W hb (hv.trans inf_le_right))
    (gc : Good W (le_inf ha hb) hv) :
    Good W (ha.trans (le_sup_left : A ≤ A ⊔ B)) (hu.trans le_sup_left) := by
  obtain ⟨r, hr⟩ := markedSquare W (le_inf ha hb) (inf_le_right : A ⊓ B ≤ B)
  have t : trivialKanFibrations r := by
    refine cancelTriv (categoricalFibrations.of_isPullback hr.flip
      (categoricalFibrations_sectionSpaceRestrictTo hq _ _)) gc ?_
    rw [← Category.assoc, hr.w, Category.assoc, restrictComp]
    exact gb
  obtain ⟨s, hs⟩ := markedSquare W ha (le_sup_left : A ≤ A ⊔ B)
  obtain ⟨u, hu'⟩ := markedSquare W hb (le_sup_right : B ≤ A ⊔ B)
  obtain ⟨v, hv'⟩ := markedSquare W (le_inf ha hb) (inf_le_left : A ⊓ B ≤ A)
  have sq : IsPullback s u v r := by
    have w : s ≫ v = u ≫ r := by
      rw [← cancel_mono (zone W (le_inf ha hb)).ι, Category.assoc, hv'.w, Category.assoc,
        hr.w, ← Category.assoc, hs.w, Category.assoc, ← Category.assoc u, hu'.w,
        Category.assoc, restrictComp, restrictComp]
    refine IsPullback.of_right ?_ w hv'.flip
    rw [hs.w, hr.w]
    exact (hu'.paste_vert (glue p q (A := A) (B := B) rfl rfl).flip).flip
  unfold Good at *
  rw [← restrictComp p q hu le_sup_left, ← Category.assoc, ← hs.w, Category.assoc]
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at t ga ⊢
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isPullback sq.flip t) ga

end Gluing


section Faces
variable {S X Y Z : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
  {k : Z ⟶ X} (W : (LeanFormalizations.Quasicategories.sectionSpace q (k ≫ p)).Subcomplex)
  (U : X.Subcomplex)

private def Covers (A : X.Subcomplex) : Prop :=
  ∃ (h : Subcomplex.range k ≤ A) (i : U ≤ A), Good W h i

private def ExtendsOn (A : X.Subcomplex) : Prop := Covers W U (U ⊔ A)

private theorem faceDist {ι : Type*} (s : Finset ι) (K : ι → X.Subcomplex)
    (R : X.Subcomplex) : s.sup (fun j ↦ K j ⊓ R) = s.sup K ⊓ R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t _ ht => rw [Finset.sup_insert, Finset.sup_insert, ht]; ext; simp; tauto

/-- Attach the maximal faces one at a time. The overlap with the faces already attached
is a union of their intersections with the new face, so the same induction handles it. -/
private theorem faceInduction {ι : Type*} (hq : categoricalFibrations q) (s : Finset ι)
    (hs : s.Nonempty) (P : X.Subcomplex → Prop)
    (meet : ∀ A B, P A → P B → P (A ⊓ B)) (one : ∀ A, P A → ExtendsOn W U A)
    (K : ι → X.Subcomplex) (hK : ∀ i ∈ s, P (K i)) : ExtendsOn W U (s.sup K) := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i s hi ih =>
    rw [Finset.sup_insert, sup_comm]
    have hp := hK i (Finset.mem_insert_self _ _)
    have hk (j) (hj : j ∈ s) := hK j (Finset.mem_insert_of_mem hj)
    by_cases h : s.Nonempty
    · obtain ⟨a, ua, ga⟩ := ih h K hk
      obtain ⟨b, ub, gb⟩ := one _ hp
      have hc := ih h (fun j ↦ K j ⊓ K i) (fun j hj ↦ meet _ _ (hk j hj) hp)
      unfold ExtendsOn at hc ⊢
      rw [faceDist, ← show (U ⊔ s.sup K) ⊓ (U ⊔ K i) = U ⊔ (s.sup K ⊓ K i) by
        ext; simp; tauto] at hc
      obtain ⟨_, uc, gc⟩ := hc
      rw [show U ⊔ (s.sup K ⊔ K i) = (U ⊔ s.sup K) ⊔ (U ⊔ K i) by
        ext; simp; tauto]
      exact ⟨_, _, attachUnion W hq a b ua uc ga gb gc⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sup_empty, bot_sup_eq]
      exact one _ hp

end Faces


section OnFaces
variable {S X Y Z L : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {k : Z ⟶ X}

private theorem cutSquare {l : L ⟶ S} {t : Z ⟶ L} (sq : IsPullback k t p l)
    {A : X.Subcomplex} (h : Subcomplex.range k ≤ A) :
    IsPullback (Subcomplex.lift k h) t (A.ι ≫ p) l := by
  have w : Subcomplex.lift k h ≫ A.ι ≫ p = t ≫ l := by
    rw [← Category.assoc, Subcomplex.lift_ι, sq.w]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun s ↦ sq.lift (s.fst ≫ A.ι) s.snd (by rw [Category.assoc, s.condition])) ?_ ?_ ?_)
  · intro s
    rw [← cancel_mono A.ι, Category.assoc, Subcomplex.lift_ι, sq.lift_fst]
  · intro s; rw [sq.lift_snd]
  · intro s m hm ht
    apply sq.hom_ext
    · rw [sq.lift_fst, ← hm, Category.assoc, Subcomplex.lift_ι]
    · rw [sq.lift_snd, ht]

private theorem markedPreimage (q : Y ⟶ S) {r : Z ⟶ S} (w : k ≫ p = r)
    (P : (Z ⟶ Y) → Prop) :
    (mapsOverSubcomplex r q P).preimage (sectionSpaceRestrictTo q k w) =
      mapsOverSubcomplex p q (fun f ↦ P (k ≫ f)) := by
  let R := sectionSpaceRestrictTo q k w
  ext d x
  change R.app d x ∈ (mapsOverSubcomplex r q P).obj d ↔ _
  unfold mapsOverSubcomplex
  rw [mem_fullSubcategory_obj, mem_fullSubcategory_obj]
  apply forall_congr'
  intro v
  have e := ConcreteCategory.congr_hom (R.naturality v.op) x
  simp only [ConcreteCategory.comp_apply] at e
  change P ((overMappingSpaceVertexEquiv (Over.mk r) (Over.mk q))
    (((LeanFormalizations.Quasicategories.sectionSpace q r).map v.op) (R.app (op (unop d)) x))).left ↔
    P (k ≫ ((overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q))
      (((LeanFormalizations.Quasicategories.sectionSpace q p).map v.op) x)).left)
  rw [← e]
  rw [← functionSpaceVertexEquiv_symm_fst, ← functionSpaceVertexEquiv_symm_fst,
    ← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
  unfold R
  rw [sectionSpaceRestrictTo_fst, NatTrans.comp_app, ConcreteCategory.comp_apply,
    functionSpaceVertexEquiv_symm_pre]

end OnFaces


private theorem changeDomain {S X Y Z : SSet.{u}} (q : Y ⟶ S) {p : X ⟶ S} {r : Z ⟶ S}
    (e : Z ≅ X) (h : e.hom ≫ p = r) : IsIso (sectionSpaceRestrictTo q e.hom h) := by
  have w : e.inv ≫ r = p := by rw [← h, e.inv_hom_id_assoc]
  refine ⟨sectionSpaceRestrictTo q e.inv w, ?_, ?_⟩
  · rw [sectionSpaceRestrictTo_comp]
    exact (sectionSpaceRestrictTo_congr _ e.inv_hom_id _ (Category.id_comp p)).trans
      (sectionSpaceRestrictTo_id _ _ _)
  · rw [sectionSpaceRestrictTo_comp]
    exact (sectionSpaceRestrictTo_congr _ e.hom_inv_id _ (Category.id_comp r)).trans
      (sectionSpaceRestrictTo_id _ _ _)

private def meetIso {X : SSet.{u}} (A B : X.Subcomplex) :
    ((A ⊓ B : X.Subcomplex) : SSet.{u}) ≅ (A.preimage B.ι : SSet.{u}) where
  hom := { app _ := ↾fun x ↦ ⟨⟨x.val, x.property.2⟩, x.property.1⟩
           naturality _ _ _ := rfl }
  inv := { app _ := ↾fun x ↦ ⟨x.val.val, x.property, x.val.property⟩
           naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

private theorem restrictTest {S X Y : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ S)
    (P : (X ⟶ Y) → Prop) (D : X.Subcomplex)
    (R : (mapsOverSubcomplex p q P : SSet.{u}) ⟶ overMappingSpace (Over.mk (D.ι ≫ p)) (Over.mk q))
    (hr : R ≫ pullback.fst _ _ = mapsOverInclusion p q P ≫ (pre D.ι).app Y)
    (ht : trivialKanFibrations R) :
    trivialKanFibrations ((mapsOverSubcomplex p q P).ι ≫
      sectionSpaceRestrictTo q D.ι (rfl : D.ι ≫ p = D.ι ≫ p)) := by
  suffices R = (mapsOverSubcomplex p q P).ι ≫
      sectionSpaceRestrictTo q D.ι (rfl : D.ι ≫ p = D.ι ≫ p) by rwa [← this]
  apply pullback.hom_ext
  · dsimp only [Over.mk_left, Over.mk_hom] at hr ⊢
    rw [hr, Category.assoc, sectionSpaceRestrictTo_fst]
    exact (Category.assoc _ _ _)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem restrictMeet {S X Y : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ S)
    (U A : X.Subcomplex) (W : (LeanFormalizations.Quasicategories.sectionSpace q (A.ι ≫ p)).Subcomplex)
    (ht : trivialKanFibrations (W.ι ≫ sectionSpaceRestrictTo q (U.preimage A.ι).ι
        (rfl : (U.preimage A.ι).ι ≫ A.ι ≫ p = (U.preimage A.ι).ι ≫ A.ι ≫ p))) :
    trivialKanFibrations (W.ι ≫ restrict p q (inf_le_right : U ⊓ A ≤ A)) := by
  let e := meetIso U A
  have w : e.hom ≫ (U.preimage A.ι).ι ≫ A.ι ≫ p = (U ⊓ A : X.Subcomplex).ι ≫ p := rfl
  have hi := changeDomain q e w
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht ⊢
  have g := MorphismProperty.comp_mem _ _ (sectionSpaceRestrictTo q e.hom w) ht
    (MorphismProperty.of_isIso _ _)
  rw [Category.assoc, sectionSpaceRestrictTo_comp] at g
  exact g

private theorem faceStep {n : ℕ} {I : Type u} {X Y Z : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ base n I) (q : Y ⟶ base n I)
    {t : Z ⟶ simplicialLeftCone (disc I)} {k : Z ⟶ X}
    (sk : IsPullback k t (p ≫ (chainIso n I).hom) (coneBase n I))
    (hp : IsCocartesianFibration t)
    (hq : ProductAt (pullback.snd q (coneIn n I))) (hR : Earlier q)
    (A : X.Subcomplex) [A.toSSet.Quasicategory] (h : Subcomplex.range k ≤ A) :
    let U := fullSubcategory X (away (p ≫ (chainIso n I).hom))
    let W := mapsOverSubcomplex (k ≫ p) q (Preserves t (q ≫ (chainIso n I).hom))
    Good W h (inf_le_right : U ⊓ A ≤ A) := by
  intro U W
  let D := fullSubcategory A.toSSet (away ((A.ι ≫ p) ≫ (chainIso n I).hom))
  have sq := cutSquare sk h
  rw [← Category.assoc] at sq
  obtain ⟨R, hr, ht⟩ := oppositeRestriction (A.ι ≫ p) q sq hp hq hR
  have g := restrictTest (A.ι ≫ p) q _ D R hr ht
  unfold Good zone toCone W
  erw [markedPreimage]
  exact restrictMeet p q U A _ g

private theorem faceFamily {n : ℕ} {I : Type u} {X Y Z : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ base n I) (q : Y ⟶ base n I)
    {t : Z ⟶ simplicialLeftCone (disc I)} {k : Z ⟶ X}
    (sk : IsPullback k t (p ≫ (chainIso n I).hom) (coneBase n I))
    (hp : IsCocartesianFibration t) (hc : categoricalFibrations q)
    (hq : ProductAt (pullback.snd q (coneIn n I))) (hR : Earlier q)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (F : ι → ObjectProperty X.HomotopyCategory)
    (hf : ∀ i, Subcomplex.range k ≤ fullSubcategory X (F i)) :
    let U := fullSubcategory X (away (p ≫ (chainIso n I).hom))
    let W := mapsOverSubcomplex (k ≫ p) q (Preserves t (q ≫ (chainIso n I).hom))
    ExtendsOn W U (s.sup fun i ↦ fullSubcategory X (F i)) := by
  intro U W
  refine faceInduction W U hc s hs (fun A ↦ Subcomplex.range k ≤ A ∧
    ∃ P, A = fullSubcategory X P) ?_ ?_ _ (fun i _ ↦ ⟨hf i, F i, rfl⟩)
  · rintro _ _ ⟨h, P, rfl⟩ ⟨g, Q, rfl⟩
    refine ⟨le_inf h g, fun x ↦ P x ∧ Q x, ?_⟩
    ext d x
    change (_ ∧ _) ↔ _
    rw [mem_fullSubcategory_obj, mem_fullSubcategory_obj, mem_fullSubcategory_obj]
    exact forall_and.symm
  · rintro _ ⟨h, P, rfl⟩
    have := fullSubcategory_quasicategory P
    exact ⟨_, _, firstUnion W h (faceStep p q sk hp hq hR _ h)⟩


private noncomputable abbrev bd (n : ℕ) (I : Type u) :=
  simplicialJoinBifunctor.map ((boundary.{u} n).ι ×ₘ 𝟙 (disc I))

private def misses {n : ℕ} {I : Type u} {X : SSet.{u}} (p : X ⟶ base n I)
    (i : Fin (n+1)) : ObjectProperty X.HomotopyCategory :=
  fun x ↦ (((p ≫ (chainIso n I).hom).app (op ⦋0⦌) (HomotopyCategory.objEquiv x)).obj 0) ≠
    Join.left (ULift.up i)

private theorem faceBlock {n : ℕ} (a : AugmentedSimplexCategory)
    (x : (LeanFormalizations.Quasicategories.terminalAugmentation.obj (Δ[n] : SSet.{u})).obj (op a))
    (hx : x ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map (boundary n).ι).app (op a))) :
    ∃ i : Fin (n+1), x ∈ Set.range
      ((LeanFormalizations.Quasicategories.terminalAugmentation.map (stdSimplex.face {i}ᶜ).ι).app (op a)) := by
  cases a with
  | star => exact ⟨0, PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩
  | of a =>
    obtain ⟨y, rfl⟩ := hx
    change ↥((boundary n : (Δ[n] : SSet.{u}).Subcomplex).obj (op a)) at y
    obtain ⟨y, h⟩ := y
    rw [boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i, ⟨y, hi⟩, rfl⟩

private theorem bdFace {n : ℕ} {I : Type u} {d : SimplexCategoryᵒᵖ} (x : (base n I).obj d)
    (hx : x ∈ (Subcomplex.range (bd n I)).obj d) :
    ∃ i : Fin (n+1), x ∈ (Subcomplex.range
      (simplicialJoinBifunctor.map ((stdSimplex.face {i}ᶜ).ι ×ₘ 𝟙 (disc I)))).obj d := by
  obtain ⟨⟨k, p⟩, rfl⟩ := (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv _ _ d).surjective x
  obtain ⟨a, b⟩ := (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff (boundary n).ι (𝟙 (disc I)) d k p).mp hx
  obtain ⟨i, hi⟩ := faceBlock _ _ a
  exact ⟨i, (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff _ _ d k p).mpr ⟨hi, b⟩⟩

private theorem leftMiss {n : ℕ} {I : Type u} (i : Fin (n+1))
    (x : (Δ[n] : SSet.{u}) _⦋0⦌) :
    ((chainIso n I).hom.app (op ⦋0⦌)
      ((simplicialJoinInl (Δ[n] : SSet.{u}) (disc I)).app _ x)).obj 0 ≠ Join.left ⟨i⟩ ↔
      stdSimplex.obj₀Equiv x ≠ i := by
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  rw [leftImage, Equiv.apply_symm_apply]
  change (Join.left ⟨j⟩ : ChainLeaves n I) ≠ Join.left ⟨i⟩ ↔ _
  simp

private theorem bdMiss {n : ℕ} {I : Type u} {d : SimplexCategoryᵒᵖ} (x : (base n I).obj d)
    (hx : x ∈ (Subcomplex.range (bd n I)).obj d) :
    ∃ i : Fin (n+1), x ∈ (fullSubcategory _ (misses (𝟙 (base n I)) i)).obj d := by
  obtain ⟨i, hi⟩ := bdFace x hx
  refine ⟨i, range_le_fullSubcategory_of_vertices _ _ ?_ d hi⟩
  intro z
  let f := (stdSimplex.face.{u} {i}ᶜ).ι
  let g := simplicialJoinBifunctor.map (f ×ₘ 𝟙 (disc I))
  change ((chainIso n I).hom.app (op ⦋0⦌) (g.app _ z)).obj 0 ≠ Join.left ⟨i⟩
  rcases simplicialJoin_vertex_mem_range _ _ z with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [← ConcreteCategory.comp_apply _ (g.app _), ← NatTrans.comp_app]
    unfold g
    rw [simplicialJoinInl_naturality, NatTrans.comp_app, ConcreteCategory.comp_apply, leftMiss]
    obtain ⟨a, h⟩ := a
    rw [stdSimplex.face_obj] at h
    intro e
    exact Finset.mem_compl.mp (h (Finset.mem_image.mpr ⟨0, by simp, rfl⟩))
      (Finset.mem_singleton.mpr e)
  · rw [← ConcreteCategory.comp_apply _ (g.app _), ← NatTrans.comp_app]
    unfold g
    rw [simplicialJoinInr_naturality, NatTrans.comp_app, ConcreteCategory.comp_apply, rightImage]
    exact fun e ↦ by cases e


private theorem omitMap {n : ℕ} (hn : 0 < n) (i : Fin (n+1)) :
    ∃ r : (Δ[n] : SSet.{u}) ⟶ (∂Δ[n] : SSet.{u}), ∀ x : (Δ[n] : SSet.{u}) _⦋0⦌,
      stdSimplex.obj₀Equiv x ≠ i → (r ≫ (boundary n).ι).app (op ⦋0⦌) x = x := by
  let j : Fin (n+1) := ⟨if i.val = 0 then 1 else i.val - 1, by split <;> omega⟩
  have bj : j.val ≤ i.val + 1 ∧ i.val ≤ j.val + 1 := by
    simp only [j]; split <;> omega
  have ji : j ≠ i := by
    intro h
    have e := congrArg Fin.val h
    simp only [j] at e
    split at e <;> omega
  let f : Fin (n+1) →o Fin (n+1) :=
    ⟨fun a ↦ if a = i then j else a, by
      intro a b hab
      change (if a = i then j else a) ≤ (if b = i then j else b)
      by_cases ha : a = i <;> by_cases hb : b = i <;>
        simp only [ha, hb, ↓reduceIte] <;> omega⟩
  let g := stdSimplex.{u}.map (SimplexCategory.mkHom f)
  have h : Subcomplex.range g ≤ boundary n := by
    rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
    rw [mem_boundary_iff_notMem_range]
    refine ⟨i, ?_⟩
    rintro ⟨a, ha⟩
    change (if x a = i then j else x a) = i at ha
    split at ha <;> contradiction
  refine ⟨Subcomplex.lift g h, fun x hx ↦ ?_⟩
  rw [Subcomplex.lift_ι]
  apply stdSimplex.obj₀Equiv.injective
  change (if stdSimplex.obj₀Equiv x = i then j else stdSimplex.obj₀Equiv x) = _
  split
  · contradiction
  · rfl

private theorem missBd {n : ℕ} {I : Type u} (hn : 0 < n) (i : Fin (n+1)) :
    fullSubcategory _ (misses (𝟙 (base n I)) i) ≤ Subcomplex.range (bd n I) := by
  obtain ⟨r, hr⟩ := omitMap.{u} hn i
  let s := simplicialJoinBifunctor.map (r ×ₘ 𝟙 (disc I))
  have hs : s ≫ bd n I = simplicialJoinBifunctor.map ((r ≫ (boundary n).ι) ×ₘ 𝟙 (disc I)) := by
    unfold s bd
    rw [← CategoryTheory.Functor.map_comp]
    exact congrArg simplicialJoinBifunctor.map (Prod.hom_ext rfl (Category.id_comp _))
  rintro ⟨⟨m⟩⟩ x hx
  let c := SSet.yonedaEquiv.symm x
  have : Quiver.IsThin (ChainLeaves n I) := isThin_join _ _
  have eq : c ≫ s ≫ bd n I = c := by
    rw [hs, ← cancel_mono (chainIso n I).hom]
    apply HigherAlgebra.Pointed.nerve_thin_hom_ext
    intro v
    have hv := (mem_fullSubcategory_obj _ x).mp hx (stdSimplex.objEquiv v)
    rw [← SSet.yonedaEquiv_symm_app] at hv
    change ((chainIso n I).hom.app (op ⦋0⦌) (c.app _ v)).obj 0 ≠ Join.left ⟨i⟩ at hv
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    apply congrArg
    rcases simplicialJoin_vertex_mem_range _ _ (c.app _ v) with ⟨a, ha⟩ | ⟨a, ha⟩
    · rw [← ha] at hv ⊢
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, simplicialJoinInl_naturality,
        NatTrans.comp_app, ConcreteCategory.comp_apply, hr a ((leftMiss i a).mp hv)]
    · rw [← ha, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, simplicialJoinInr_naturality,
        Category.id_comp]
  exact ⟨SSet.yonedaEquiv (c ≫ s), (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans eq)).trans
      (Equiv.apply_symm_apply _ _))⟩


private theorem bdUnion {n : ℕ} {I : Type u} {X : SSet.{u}} (hn : 0 < n) (p : X ⟶ base n I) :
    Subcomplex.range (pullback.fst p (bd n I)) =
      fullSubcategory X (away (p ≫ (chainIso n I).hom)) ⊔
        Finset.univ.sup (fun i : Fin n ↦ fullSubcategory X (misses p i.castSucc)) := by
  rw [Finset.sup_univ_eq_iSup]
  ext d x
  have e (i : Fin (n+1)) : x ∈ (fullSubcategory X (misses p i)).obj d ↔
      p.app d x ∈ (fullSubcategory _ (misses (𝟙 (base n I)) i)).obj d := by
    rw [mem_fullSubcategory_obj, mem_fullSubcategory_obj]
    apply forall_congr'
    intro v
    have w := ConcreteCategory.congr_hom (p.naturality v.op) x
    simp only [ConcreteCategory.comp_apply] at w
    change ((chainIso n I).hom.app _ (p.app _ (X.map v.op x))).obj 0 ≠ Join.left ⟨i⟩ ↔
      ((chainIso n I).hom.app _ ((base n I).map v.op (p.app _ x))).obj 0 ≠ Join.left ⟨i⟩
    rw [w]
  change _ ↔ x ∈ (fullSubcategory X (misses p (Fin.last n))).obj d ∨
    x ∈ (⨆ i : Fin n, fullSubcategory X (misses p i.castSucc)).obj d
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨i, hi⟩ := bdMiss (p.app d ((pullback.fst p (bd n I)).app d y))
      ⟨(pullback.snd p (bd n I)).app d y, ConcreteCategory.congr_hom
        (congr_app (IsPullback.of_hasPullback p (bd n I)).w.symm d) y⟩
    revert hi
    refine Fin.lastCases ?_ ?_ i
    · exact fun h ↦ Or.inl ((e _).mpr h)
    · exact fun j h ↦ Or.inr ⟨j, (e _).mpr h⟩
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, x ∈ (fullSubcategory X (misses p i)).obj d := by
      rcases h with h | ⟨i, h⟩
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    obtain ⟨y, hy⟩ := missBd hn i d ((e i).mp hi)
    obtain ⟨z, hz, -⟩ := Types.exists_of_isPullback
      ((IsPullback.of_hasPullback p (bd n I)).map ((evaluation _ _).obj d)) x y hy.symm
    exact ⟨z, hz⟩

private theorem containsLast {n : ℕ} {I : Type u} {X : SSet.{u}} (p : X ⟶ base n I)
    (i : Fin n) : Subcomplex.range (pullback.fst p (coneIn n I)) ≤
      fullSubcategory X (misses p i.castSucc) := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  change (((p ≫ (chainIso n I).hom).app (op ⦋0⦌))
    ((pullback.fst p (coneIn n I)).app _ x)).obj 0 ≠ Join.left ⟨i.castSucc⟩
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, (coneSquare p).w,
    NatTrans.comp_app, ConcreteCategory.comp_apply]
  rcases coneCases ((pullback.snd p (coneIn n I)).app (op ⦋0⦌) x) with h | ⟨j, h⟩
  · rw [h, conePointImage]
    change (Join.left ⟨Fin.last n⟩ : ChainLeaves n I) ≠ Join.left ⟨i.castSucc⟩
    simpa using (Fin.castSucc_ne_last i).symm
  · rw [h, coneLeafImage]
    exact fun e ↦ by cases e

private theorem boundaryStep {n : ℕ} {I : Type u} {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (hn : 0 < n) (p : X ⟶ base n I) (q : Y ⟶ base n I)
    (hp : IsCocartesianFibration (pullback.snd p (coneIn n I))) (hc : categoricalFibrations q)
    (hq : ProductAt (pullback.snd q (coneIn n I))) (hR : Earlier q) :
    let U := fullSubcategory X (away (p ≫ (chainIso n I).hom))
    let k := pullback.fst p (coneIn n I)
    let W := mapsOverSubcomplex (k ≫ p) q
      (Preserves (pullback.snd p (coneIn n I)) (q ≫ (chainIso n I).hom))
    Covers W U (Subcomplex.range (pullback.fst p (bd n I))) := by
  intro U k W
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [bdUnion hn]
  exact faceFamily p q (coneSquare p) hp hc hq hR Finset.univ Finset.univ_nonempty
    (fun i : Fin n ↦ misses p i.castSucc) (containsLast p)


section Cancel
variable {S X Y Z T : SSet.{u}} {p : X ⟶ S} (q : Y ⟶ S) {k : Z ⟶ X}
    (P : (Z ⟶ Y) → Prop)

private theorem markedPB (p : X ⟶ S) (j : T ⟶ X) (a : Z ⟶ T) (w : a ≫ j = k) {p' : T ⟶ S} (v : j ≫ p = p') :
    ∃ r : (mapsOverSubcomplex p q (fun f ↦ P (k ≫ f)) : SSet.{u}) ⟶
        (mapsOverSubcomplex p' q (fun f ↦ P (a ≫ f)) : SSet.{u}),
      IsPullback r (mapsOverSubcomplex p q (fun f ↦ P (k ≫ f))).ι
        (mapsOverSubcomplex p' q (fun f ↦ P (a ≫ f))).ι
        (sectionSpaceRestrictTo q j v) := by
  subst k
  have e := markedPreimage q v (fun f ↦ P (a ≫ f))
  rw [show (fun f : X ⟶ Y ↦ P ((a ≫ j) ≫ f)) = (fun f ↦ P (a ≫ j ≫ f)) by
    funext f; rw [Category.assoc]]
  rw [← e]
  exact ⟨_, Subcomplex.isPullback_fromPreimage _ _⟩

private theorem compCut (p : X ⟶ S) {U A : X.Subcomplex} (i : U ≤ A) :
    sectionSpaceRestrictTo q A.ι (rfl : A.ι ≫ p = A.ι ≫ p) ≫ restrict p q i =
      sectionSpaceRestrictTo q U.ι (rfl : U.ι ≫ p = U.ι ≫ p) := by
  unfold restrict
  rw [sectionSpaceRestrictTo_comp]
  exact sectionSpaceRestrictTo_congr _ (Subcomplex.homOfLE_ι _) _ _

private theorem cancelBoundary (p : X ⟶ S) (j : T ⟶ X) [Mono j]
    (a : Z ⟶ T) (w : a ≫ j = k) (hc : categoricalFibrations q)
    (U : X.Subcomplex)
    (hb : Covers (mapsOverSubcomplex (k ≫ p) q P) U (Subcomplex.range j))
    (hu : trivialKanFibrations ((mapsOverSubcomplex p q (fun f ↦ P (k ≫ f))).ι ≫
      sectionSpaceRestrictTo q U.ι (rfl : U.ι ≫ p = U.ι ≫ p))) :
    ∃ r : (mapsOverSubcomplex p q (fun f ↦ P (k ≫ f)) : SSet.{u}) ⟶
        (mapsOverSubcomplex (j ≫ p) q (fun f ↦ P (a ≫ f)) : SSet.{u}),
      r ≫ mapsOverInclusion (j ≫ p) q (fun f ↦ P (a ≫ f)) =
        mapsOverInclusion p q (fun f ↦ P (k ≫ f)) ≫ (pre j).app Y ∧ trivialKanFibrations r := by
  obtain ⟨h, i, g⟩ := hb
  unfold Good zone toCone at g
  erw [markedPreimage] at g
  let A := Subcomplex.range j
  let l := Subcomplex.lift k h
  obtain ⟨r, hr⟩ := markedPB q P p A.ι l (Subcomplex.lift_ι k h) rfl
  have t : trivialKanFibrations r := by
    refine cancelTriv (categoricalFibrations.of_isPullback hr.flip
      (categoricalFibrations_sectionSpaceRestrictTo hc _ _)) g ?_
    rw [← Category.assoc, hr.w, Category.assoc]
    erw [compCut q p i]
    exact hu
  let b := Subcomplex.toRange j
  have wb : a ≫ b = l := by
    rw [← cancel_mono A.ι, Category.assoc, show b ≫ A.ι = j from Subcomplex.toRange_ι j, w]
    exact (Subcomplex.lift_ι _ _).symm
  have eb : b ≫ A.ι ≫ p = j ≫ p := by rw [← Category.assoc, Subcomplex.toRange_ι]
  have hi := changeDomain q (asIso b) eb
  obtain ⟨s, hs⟩ := markedPB q P (A.ι ≫ p) b a wb eb
  have : IsIso s := hs.isIso_fst_of_isIso hi
  refine ⟨r ≫ s, ?_, ?_⟩
  · have eq := (hr.paste_horiz hs).w
    rw [sectionSpaceRestrictTo_comp, sectionSpaceRestrictTo_congr q (Subcomplex.toRange_ι j) _ rfl] at eq
    unfold mapsOverInclusion
    erw [← Category.assoc, eq, Category.assoc, sectionSpaceRestrictTo_fst, Category.assoc]
    rfl
  · rw [trivialKanFibrations_eq_rlp_monomorphisms] at t ⊢
    exact MorphismProperty.comp_mem _ _ _ t (MorphismProperty.of_isIso _ _)

end Cancel


section Compare
variable {n : ℕ} {I : Type u} {X Y Z T A B C : SSet.{u}}

private theorem compareTest {p : X ⟶ nerve (ChainLeaves n I)}
    {j : A ⟶ X} [Mono j] {a : Z ⟶ A} {a' : T ⟶ A}
    {t : Z ⟶ simplicialLeftCone (disc I)} {t' : T ⟶ simplicialLeftCone (disc I)}
    (s : IsPullback (a ≫ j) t p (coneBase n I))
    (s' : IsPullback (a' ≫ j) t' p (coneBase n I))
    (q : Y ⟶ B) (f : A ⟶ Y) (h : Preserves t q (a ≫ f)) :
    Preserves t' q (a' ≫ f) := by
  intro e he
  let m := s.lift _ _ s'.w
  have hm : m ≫ a = a' := by rw [← cancel_mono j, Category.assoc, s.lift_fst]
  have hc : IsCocartesianEdge t (e ≫ m) := by
    rw [coneCocartesian s, Category.assoc, show m ≫ a ≫ j = a' ≫ j from s.lift_fst _ _ _]
    exact (coneCocartesian s' e).mp he
  have hg := h _ hc
  rwa [Category.assoc, ← Category.assoc m, hm] at hg

private theorem pasting {p : X ⟶ base n I} {j : A ⟶ X} {r : A ⟶ B} {b : B ⟶ base n I}
    (s : IsPullback j r p b) {w : simplicialLeftCone (disc I) ⟶ B} (hw : w ≫ b = coneIn n I) :
    IsPullback (pullback.fst r w ≫ j) (pullback.snd r w) (p ≫ (chainIso n I).hom) (coneBase n I) := by
  have t := (IsPullback.of_hasPullback r w).paste_horiz s
  rw [hw] at t
  have h : IsPullback (coneIn n I) (𝟙 _) (chainIso n I).hom (coneBase n I) :=
    IsPullback.of_vert_isIso ⟨(Category.id_comp _).symm⟩
  have u := t.paste_vert h
  rwa [Category.comp_id] at u

private theorem boundaryKeeps {p : X ⟶ base n I} {q : Y ⟶ base n I}
    {j : A ⟶ X} [Mono j] {r : A ⟶ B} {b : B ⟶ base n I} {d : C ⟶ Y} {v : C ⟶ B}
    (s : IsPullback j r p b) (u : IsPullback d v q b)
    {w : simplicialLeftCone (disc I) ⟶ B} (hw : w ≫ b = coneIn n I)
    {a : pullback p (coneIn n I) ⟶ A} (ha : a ≫ j = pullback.fst p (coneIn n I))
    (f : A ⟶ C) (hf : f ≫ v = r) :
    Keeps r v w f ↔ Preserves (pullback.snd p (coneIn n I)) (q ≫ (chainIso n I).hom)
      (a ≫ f ≫ d) := by
  have sk := coneSquare p
  rw [← ha] at sk
  have sa := pasting s hw
  have sd := pasting u hw
  constructor
  · rintro ⟨g, hg, -, hc⟩
    apply compareTest sa sk
    intro e he
    have h := (coneCocartesian sd _).mp (hc _ he)
    rwa [Category.assoc, ← Category.assoc g, hg, Category.assoc] at h
  · intro h
    have h' := compareTest sk sa _ _ h
    have e : (pullback.fst r w ≫ f) ≫ v = pullback.snd r w ≫ w := by
      rw [Category.assoc, hf, pullback.condition]
    refine ⟨pullback.lift _ _ e, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, fun z hz ↦
      (coneCocartesian sd _).mpr ?_⟩
    rw [Category.assoc, ← Category.assoc (pullback.lift _ _ e), pullback.lift_fst, Category.assoc]
    exact h' _ hz

end Compare

private theorem sourceEq {n : ℕ} {I : Type u} {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ base n I) (q : Y ⟶ base n I) :
    mapsOverSubcomplex p q (Keeps p q (coneIn n I)) =
      mapsOverSubcomplex p q (fun f ↦ Preserves (pullback.snd p (coneIn n I))
        (q ≫ (chainIso n I).hom) (pullback.fst p (coneIn n I) ≫ f)) := by
  ext d x
  unfold mapsOverSubcomplex
  rw [mem_fullSubcategory_obj, mem_fullSubcategory_obj]
  apply forall_congr'
  intro v
  let f := overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q)
    ((overMappingSpace (Over.mk p) (Over.mk q)).map v.op x)
  exact (keepsIff p q f.left (Over.w f)).trans (testLast (coneSquare p) (q ≫ (chainIso n I).hom) f.left).symm

private theorem coneBoundary {n : ℕ} (hn : 0 < n) (I : Type u) :
    ∃ w : simplicialLeftCone (disc I) ⟶ (simplicialJoin (∂Δ[n] : SSet.{u}) (disc I)),
      w ≫ bd n I = coneIn n I := by
  let x : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last n)
  let z : (∂Δ[n] : SSet.{u}) _⦋0⦌ := ⟨x, by rw [boundary_obj_eq_univ _ _ hn]; trivial⟩
  refine ⟨simplicialJoinBifunctor.map ((SSet.const z : Δ[0] ⟶ _) ×ₘ 𝟙 (disc I)), ?_⟩
  unfold bd coneIn
  erw [← CategoryTheory.Functor.map_comp]
  exact congrArg simplicialJoinBifunctor.map (Prod.hom_ext (SSet.const_comp _ _) (Category.id_comp _))


private theorem ambientBoundary {n : ℕ} {I : Type u} {X Y : SSet.{u}}
    [Y.Quasicategory] (hn : 0 < n) (p : X ⟶ base n I) (q : Y ⟶ base n I)
    (hi : innerFibrations p) (hp : IsCocartesianFibration (pullback.snd p (coneIn n I)))
    (hq : ProductAt (pullback.snd q (coneIn n I))) (hR : Earlier q)
    (a : pullback p (coneIn n I) ⟶ pullback p (bd n I))
    (ha : a ≫ pullback.fst p (bd n I) = pullback.fst p (coneIn n I)) :
    let j := pullback.fst p (bd n I)
    let P := Preserves (pullback.snd p (coneIn n I)) (q ≫ (chainIso n I).hom)
    ∃ r : (mapsOverSubcomplex p q (Keeps p q (coneIn n I)) : SSet.{u}) ⟶
        (mapsOverSubcomplex (j ≫ p) q (fun f ↦ P (a ≫ f)) : SSet.{u}),
      r ≫ mapsOverInclusion (j ≫ p) q (fun f ↦ P (a ≫ f)) =
        mapsOverInclusion p q (Keeps p q (coneIn n I)) ≫ (pre j).app Y ∧ trivialKanFibrations r := by
  intro j P
  have : X.Quasicategory := (innerFibration_iff_quasicategory_of_iso_nerve (chainIso n I) p).mp
    ((innerFibration_iff _).mpr hi)
  have hc := (categoricalFibrations.cancel_right_of_respectsIso q (chainIso n I).hom).mp
    (categoricalOverChain _)
  have : Mono (bd n I) := simplicialJoin_map_mono _ _
  have : Mono j := inferInstanceAs (Mono (pullback.fst p (bd n I)))
  obtain ⟨R, h, t⟩ := oppositeRestriction p q (coneSquare p) hp hq hR
  have hu := restrictTest p q _ _ R h t
  unfold mapsOverInclusion
  rw [sourceEq p q]
  exact cancelBoundary q P p j a ha hc _ (boundaryStep hn p q hp hc hq hR) hu

private theorem liftCone {n : ℕ} {I : Type u} {X : SSet.{u}} (p : X ⟶ base n I)
    {w : simplicialLeftCone (disc I) ⟶ simplicialJoin (∂Δ[n] : SSet.{u}) (disc I)}
    (hw : w ≫ bd n I = coneIn n I) :
    ∃ a : pullback p (coneIn n I) ⟶ pullback p (bd n I),
      a ≫ pullback.fst p (bd n I) = pullback.fst p (coneIn n I) := by
  have e : pullback.fst p (coneIn n I) ≫ p = (pullback.snd p (coneIn n I) ≫ w) ≫ bd n I := by
    rw [Category.assoc, hw, pullback.condition]
  exact ⟨pullback.lift _ _ e, pullback.lift_fst _ _ _⟩

/-- Higher Algebra 2.4.4.5, corrected by condition (R). The last-cone test computes
relative right Kan extension off the last vertex, both on the simplex and, by
finite gluing, on its boundary. The family of cone legs may be empty. -/
public theorem cocartesianBoundaryRestriction : HASpec.cocartesianBoundaryRestriction.{u} := by
  intro I _ S L j v leg pt fiber productCondition Fun map Fun₀ mappingCondition
    n hn B A last l b X Y _ p q hi _ hp hq hR
  have ht : ProductAt (I := I) (pullback.snd q l) := by
    obtain ⟨hc, T, hT, h⟩ := hq
    refine ⟨hc, T, fun s ↦ ?_, h⟩
    obtain ⟨e, a, h₀, h₁, ha, ha₀, ha₁, H⟩ := hT s
    obtain ⟨g, rfl⟩ : ∃ g : Edge v (leg s), SSet.yonedaEquiv.symm g.edge = e :=
      h₀ ▸ h₁ ▸ HigherAlgebra.Quasicategories.exists_edge_eq e
    exact ⟨g, (β_ _ _).hom ≫ a, ha₀, ha₁, congr((β_ _ _).hom ≫ $ha), H⟩
  obtain ⟨w, hw⟩ := coneBoundary hn I
  obtain ⟨a, ha⟩ := liftCone p hw
  have : Mono b := simplicialJoin_map_mono _ _
  let P := Preserves (pullback.snd p l) (q ≫ (chainIso n I).hom)
  have sp := IsPullback.of_hasPullback p b
  have sq := IsPullback.of_hasPullback q b
  obtain ⟨e, he⟩ := exists_mapsOverSubcomplex_iso_of_isPullback sq sp.w.symm
    (Q := Keeps (pullback.snd p b) (pullback.snd q b) w) (Q' := fun f ↦ P (a ≫ f))
    (boundaryKeeps sp sq hw ha)
  obtain ⟨r, hr, tr⟩ := ambientBoundary hn p q hi hp.1 ht hR a ha
  refine ⟨w, hw, r ≫ e.inv, ?_, ?_⟩
  · change (r ≫ e.inv) ≫ mapsOverInclusion _ _ (Keeps _ _ w) ≫ (ihom _).map _ =
      mapsOverInclusion p q (Keeps p q l) ≫ (pre (pullback.fst p b)).app Y
    rw [← he, Category.assoc, e.inv_hom_id_assoc]
    exact hr
  · rw [trivialKanFibrations_eq_rlp_monomorphisms] at tr ⊢
    exact MorphismProperty.comp_mem _ _ _ tr (MorphismProperty.of_isIso _ _)

end HABook
