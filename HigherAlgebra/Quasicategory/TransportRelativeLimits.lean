module

public import HigherAlgebra.Quasicategory.DiscreteCone
public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianFamilies
import HigherAlgebra.Quasicategory.CocartesianEdgePrecomposition
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimitBaseChange
import HigherAlgebra.Quasicategory.TransportMappingSpaces
import LeanFormalizations.Quasicategories.CocartesianBaseChange

/-!
# Transport along a family of edges and relative limits

Let `p : X ⟶ S` be a coCartesian fibration and let `g j : T ⟶ T' j` be edges of `S`. Let `F` be a
map from the fiber over `T` to the product of the fibers over the objects `T' j`, whose components
are transports along the edges `g j`. An object `y` of the fiber over `T` gives a cone in `X` with
cone point `y`, whose legs are the coCartesian edges from `y` to the components of `F(y)`. We show
that this cone is a limit relative to `p` if and only if `F` is an equivalence on all mapping spaces
with target `y` (`isRelativeLimitDiagram_iff_of_isEdgeTransport`).

It suffices to test the cone after base change to the nerves of partially ordered sets. There a
relative limit is a condition on mapping spaces, and a coCartesian lift moves the source into the
fiber over the image of the cone point.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (IsCocartesianFibration simplicialLeftCone simplicialLeftConePoint)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpaceMap)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S : SSet.{u}} {p : X ⟶ S} {J : Type u} {T : S _⦋0⦌} {T' : J → S _⦋0⦌}
  {g : ∀ j, Edge T (T' j)} {F : strictFiber p T ⟶ ∏ᶜ fun j ↦ strictFiber p (T' j)}
  {H : J → (strictFiber p T ⊗ Δ[1] ⟶ X)}

/-- A cone over a discrete diagram in the nerve of a category is a family of morphisms with a common
source. -/
private theorem exists_nerve_cone {C : Type u} [SmallCategory C]
    (v : simplicialLeftCone (nerve (Discrete J)) ⟶ nerve C) :
    ∃ (N : C) (R : J → C) (r : ∀ j, N ⟶ R j),
      simplicialLeftConePoint.app _ ≫ v = SSet.const (ComposableArrows.mk₀ N) ∧
        ∀ j, discreteConeLeg j ≫ v = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (r j)) := by
  obtain ⟨N, hN⟩ : ∃ N : C, simplicialLeftConePoint.app _ ≫ v =
      SSet.const (ComposableArrows.mk₀ N) := by
    obtain ⟨N, hN⟩ := nerveEquiv.symm.surjective
      (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ v))
    exact ⟨N, SSet.yonedaEquiv.injective
      (hN.symm.trans (SSet.yonedaEquiv_const (X := nerve C) (nerveEquiv.symm N)).symm)⟩
  have h (j) : ∃ (R : C) (r : N ⟶ R), discreteConeLeg j ≫ v =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ r) := by
    let e := SSet.yonedaEquiv (discreteConeLeg j ≫ v)
    obtain ⟨R, hR⟩ := nerveEquiv.symm.surjective ((nerve C).δ 0 e)
    have h₁ : (nerve C).δ 1 e = nerveEquiv.symm N := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_discreteConeLeg, hN]
      exact SSet.yonedaEquiv_const (X := nerve C) (nerveEquiv.symm N)
    obtain ⟨r, hr⟩ := nerve.edgeMk_surjective (Edge.mk e h₁ hR.symm)
    exact ⟨R, r, SSet.yonedaEquiv.injective
      ((congrArg Edge.edge hr).symm.trans (Equiv.apply_symm_apply _ _).symm)⟩
  choose R r hr using h
  exact ⟨N, R, r, hN, hr⟩

/-- Let `c` be the cone with cone point `y` whose legs are the edges of the transports at `y`. After
base change to the nerve of a category, a lift `c'` of `c` is a family of edges `e j` over morphisms
`r j : N ⟶ R j`. Two conditions on these edges are described. The cone `c'` is a relative limit if
and only if all mapping spaces decompose along the edges `e j`. For an object `x` of the fiber over
`T`, viewed over `N`, the mapping space over the identity of `N` decomposes if and only if `F` is a
homotopy equivalence on the mapping space from `x` to `y`. -/
private theorem exists_base_change (hH : ∀ j, IsEdgeTransport p (g j) (F ≫ Pi.π _ j) (H j))
    (y : (strictFiber p T) _⦋0⦌) {c : simplicialLeftCone (nerve (Discrete J)) ⟶ X}
    (hc : simplicialLeftConePoint.app _ ≫ c = SSet.const ((pullback.fst _ _ : _ ⟶ X).app _ y))
    (hl : ∀ j, discreteConeLeg j ≫ c = lift (SSet.const y) (𝟙 _) ≫ H j)
    {C : Type u} [SmallCategory C] (b : nerve C ⟶ S)
    [(pullback p b).Quasicategory]
    (c' : simplicialLeftCone (nerve (Discrete J)) ⟶ pullback p b)
    (hc' : c' ≫ pullback.fst p b = c) :
    ∃ (N : C) (R : J → C) (r : ∀ j, N ⟶ R j) (y' : (pullback p b) _⦋0⦌)
      (z : J → (pullback p b) _⦋0⦌) (e : ∀ j, Edge y' (z j)) (k : strictFiber p T ⟶ pullback p b)
      (s : strictFiber p T ⟶ Δ[0]),
      IsPullback k s (pullback.snd p b) (SSet.const (ComposableArrows.mk₀ N)) ∧
      (∀ j, EdgeOver (pullback.snd p b) (e j) (r j)) ∧
      (pullback.snd p b).app (op ⦋0⦌) y' = ComposableArrows.mk₀ N ∧
      (IsRelativeLimitDiagram (pullback.snd p b) c' ↔
        ∀ (z' : (pullback p b) _⦋0⦌) (M : C) (f : M ⟶ N),
          (pullback.snd p b).app (op ⦋0⦌) z' = ComposableArrows.mk₀ M →
            IsMappingSpaceProduct (pullback.snd p b) r f z' y' z e) ∧
      ∀ x, IsMappingSpaceProduct (pullback.snd p b) r (𝟙 N) (k.app (op ⦋0⦌) x) y' z e ↔
        HasSimplicialHomotopyInverse (rightMappingSpaceMap F x y) := by
  obtain ⟨N, R, r, hN, hr⟩ := exists_nerve_cone (c' ≫ pullback.snd p b)
  have sq : IsPullback (pullback.fst p b) (pullback.snd p b) p b := IsPullback.of_hasPullback p b
  have fst_y : (SSet.const y : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.fst _ _ ≫ p = SSet.const T := by
    rw [pullback.condition, ← Category.assoc, SSet.comp_const]
  have hδ₁ (j) : stdSimplex.δ 1 ≫ (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (r j)) :
      (Δ[1] : SSet.{u}) ⟶ nerve C) = SSet.const (ComposableArrows.mk₀ N) := by
    refine (nerve.edgeMk (r j)).δ_one_yonedaEquiv_symm.trans ?_
    exact SSet.yonedaEquiv_symm_zero _
  have hδ₀ (j) : stdSimplex.δ 0 ≫ (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (r j)) :
      (Δ[1] : SSet.{u}) ⟶ nerve C) = SSet.const (ComposableArrows.mk₀ (R j)) := by
    refine (nerve.edgeMk (r j)).δ_zero_yonedaEquiv_symm.trans ?_
    exact SSet.yonedaEquiv_symm_zero _
  -- `b` sends the morphisms `r j` to the edges `g j`
  have hbN : (SSet.const (ComposableArrows.mk₀ N) : (Δ[0] : SSet.{u}) ⟶ _) ≫ b = SSet.const T := by
    rw [← hN, Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% hc', reassoc_of% hc,
      ← SSet.const_comp, Category.assoc, fst_y]
  have hbr (j) : SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (r j)) ≫ b =
      SSet.yonedaEquiv.symm (g j).edge := by
    rw [← hr j, Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% hc',
      reassoc_of% hl j, (hH j).comp_eq, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
      Category.id_comp]
  have hbR (j) : (SSet.const (ComposableArrows.mk₀ (R j)) : (Δ[0] : SSet.{u}) ⟶ _) ≫ b =
      SSet.const (T' j) := by
    have h₂ := (g j).δ_zero_yonedaEquiv_symm
    rw [SSet.yonedaEquiv_symm_zero] at h₂
    rw [← h₂, ← hbr j, ← Category.assoc, hδ₀ j]
  have pb {M : C} {t : S _⦋0⦌}
      (h : (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ _) ≫ b = SSet.const t) :
      ∃ k : strictFiber p t ⟶ pullback p b, k ≫ pullback.fst p b = pullback.fst _ _ ∧
        IsPullback k (pullback.snd _ _) (pullback.snd p b)
          (SSet.const (ComposableArrows.mk₀ M)) := by
    have w : pullback.fst p (SSet.const t) ≫ p =
        (pullback.snd p (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S) ≫
          SSet.const (ComposableArrows.mk₀ M)) ≫ b := by
      rw [Category.assoc, h, pullback.condition]
    refine ⟨sq.lift _ _ w, sq.lift_fst _ _ w, ?_⟩
    refine IsPullback.of_right (h₁₂ := pullback.fst p b) (v₁₃ := p) (h₂₂ := b) ?_
      (sq.lift_snd _ _ w) sq
    rw [sq.lift_fst, h]
    exact IsPullback.of_hasPullback _ _
  obtain ⟨k, hk, hkp⟩ := pb hbN
  choose l hl' hlp using fun j ↦ pb (hbR j)
  have w (j) : H j ≫ p = (snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (r j))) ≫ b := by
    rw [(hH j).comp_eq, Category.assoc, hbr]
  let H' (j) := sq.lift _ _ (w j)
  have hH₁ (j) : H' j ≫ pullback.fst p b = H j := sq.lift_fst _ _ (w j)
  have hH₂ (j) : H' j ≫ pullback.snd p b = _ := sq.lift_snd _ _ (w j)
  have h₀ (j) : ι₀ ≫ H' j = k := by
    apply sq.hom_ext
    · rw [Category.assoc, hH₁, hk, (hH j).ι₀_comp]
    · rw [Category.assoc, hH₂, hkp.w, ← hδ₁ j, stdSimplex.δ_one_eq_const, ← Category.assoc, ι₀_snd,
        ← Category.assoc, SSet.comp_const]
  have h₁ (j) : ι₁ ≫ H' j = (F ≫ Pi.π _ j) ≫ l j := by
    apply sq.hom_ext
    · rw [Category.assoc, hH₁, Category.assoc, hl', (hH j).ι₁_comp]
    · rw [Category.assoc, hH₂, Category.assoc, (hlp j).w, ← hδ₀ j, stdSimplex.δ_zero_eq_const,
        ← Category.assoc, ι₁_snd, ← Category.assoc, ← Category.assoc, SSet.comp_const]
  choose e he using fun j ↦ exists_edge_of_cylinder (H' j) (h₀ j) (h₁ j) y
  have hey (j) : EdgeOver (pullback.snd p b) (e j) (r j) := edgeOver_of_cylinder (hH₂ j) (he j)
  have hy : (pullback.snd p b).app (op ⦋0⦌) (k.app (op ⦋0⦌) y) = ComposableArrows.mk₀ N :=
    ConcreteCategory.congr_hom (congr_app hkp.w (op ⦋0⦌)) y
  refine ⟨N, R, r, k.app _ y, _, e, k, _, hkp, hey, hy, ?_, fun x ↦ ?_⟩
  · refine isRelativeLimitDiagram_iff_isMappingSpaceProduct ?_ (fun j ↦ ?_) hey hy
    · apply sq.hom_ext
      · rw [Category.assoc, hc', hc, SSet.const_comp, ← hk]
        rfl
      · rw [Category.assoc, hN, SSet.const_comp, hy]
    · rw [he j]
      apply sq.hom_ext
      · rw [Category.assoc, hc', hl, Category.assoc, hH₁]
      · rw [Category.assoc, hr, Category.assoc, hH₂, ← Category.assoc,
          CartesianMonoidalCategory.lift_snd, Category.id_comp]
  · refine isMappingSpaceProduct_iff_of_cocartesian_cylinder hkp hlp F H' h₀ h₁ hH₂
      (fun j a ↦ ?_) x y e he
    refine (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback sq _
        ((HigherToposTheory.isCocartesianEdge_iff_shared _ _).1 ?_))
    rw [Category.assoc, hH₁]
    exact (hH j).isCocartesianEdge a

/-- Let `p` be a coCartesian fibration and let the components of `F` be transports along edges
`g j` with source `T`. For an object `y` of the fiber over `T`, consider the cone with cone point
`y` whose legs are the edges of the transports at `y`. This cone is a limit relative to `p` if and
only if `F` is a homotopy equivalence on all mapping spaces with target `y`. -/
theorem isRelativeLimitDiagram_iff_of_isEdgeTransport (hp : IsCocartesianFibration p)
    (hH : ∀ j, IsEdgeTransport p (g j) (F ≫ Pi.π _ j) (H j)) (y : (strictFiber p T) _⦋0⦌)
    {c : simplicialLeftCone (nerve (Discrete J)) ⟶ X}
    (hc : simplicialLeftConePoint.app _ ≫ c = SSet.const ((pullback.fst _ _ : _ ⟶ X).app _ y))
    (hl : ∀ j, discreteConeLeg j ≫ c = lift (SSet.const y) (𝟙 _) ≫ H j) :
    IsRelativeLimitDiagram p c ↔
      ∀ x, HasSimplicialHomotopyInverse (rightMappingSpaceMap F x y) := by
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qP {C : Type u} [SmallCategory C] (b : nerve C ⟶ S) : (pullback p b).Quasicategory :=
    have : InnerFibration (pullback.snd p b) := (innerFibration_iff _).2
      (innerFibrations.of_isPullback (IsPullback.of_hasPullback p b) (mem_innerFibrations p))
    quasicategory_of_innerFibration (pullback.snd p b)
  constructor
  · intro h x
    let i : simplicialLeftCone (nerve (Discrete J)) ≅
        nerve (Join (ULift.{u} (Fin 1)) (Discrete J)) :=
      HigherToposTheory.simplicialJoinBifunctor.mapIso
        (Iso.prod (stdSimplex.isoNerve 0) (Iso.refl _)) ≪≫
          (LeanFormalizations.Quasicategories.nerveJoinIso _ _).symm
    let b := i.inv ≫ c ≫ p
    have w : c ≫ p = i.hom ≫ b := (Iso.hom_inv_id_assoc _ _).symm
    have := qP b
    obtain ⟨N, R, r, y', z, e, k, s, hk, -, -, h₁, h₂⟩ :=
      exists_base_change hH y hc hl b (pullback.lift _ _ w) (pullback.lift_fst _ _ _)
    exact (h₂ x).1 (h₁.1 (isRelativeLimitDiagram_of_isPullback (IsPullback.of_hasPullback p b)
      (by rwa [pullback.lift_fst])) _ _ (𝟙 N)
        (ConcreteCategory.congr_hom (congr_app hk.w (op ⦋0⦌)) x))
  · intro h
    refine (isRelativeLimitDiagram_iff_forall_nerve (fun _ _ ⟨i⟩ ↦ Discrete.ext
      (Discrete.eq_of_hom i.hom)) p c).2 fun C _ _ hC b c' hc' ↦ ?_
    have := qP b
    obtain ⟨N, R, r, y', z, e, k, s, hk, he, hy', h₁, h₂⟩ :=
      exists_base_change hH y hc hl b c' hc'
    refine h₁.2 fun z' M f hz' ↦ ?_
    obtain ⟨z'', d, hd, hdc⟩ := exists_cocartesian_edge
      (HigherToposTheory.isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p b) hp)
        (nerve.edgeMk f) hz'
    refine IsMappingSpaceProduct.of_isCocartesianLift_source hC ⟨hd, hdc⟩ hy' he fun a ha ↦ ?_
    obtain ⟨x, rfl⟩ : ∃ x, k.app (op ⦋0⦌) x = a := by
      have w : (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.snd p b =
          𝟙 _ ≫ SSet.const (ComposableArrows.mk₀ N) := by
        rw [SSet.const_comp, ha, Category.id_comp]
      refine ⟨SSet.yonedaEquiv (hk.lift _ _ w), ?_⟩
      rw [← SSet.yonedaEquiv_comp, hk.lift_fst, SSet.yonedaEquiv_const]
    exact (h₂ x).2 (h x)

end HigherAlgebra.Quasicategory
