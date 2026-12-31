module

public import HigherAlgebra.Operad.Cartesian.UnitExtension
import HigherAlgebra.Operad.HomotopySymmetricMonoidal
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Quasicategory.CartesianEdgeMappingSpaces
import HigherAlgebra.Quasicategory.CocartesianFamilyExtension
import HigherAlgebra.Quasicategory.CocartesianHomotopies
import HigherAlgebra.Quasicategory.CocartesianHomotopyFactorization
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.ColocalizingTransformation
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# The tensor product of all components as a functor

Let `p : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category whose unit is final, and let `C` be its
fiber over `⟨1⟩`. We construct a functor `T : X ⟶ C` that takes the tensor product of all components
of an object (`HasFinalUnit.exists_totalTensorProduct`). There is no natural transformation from the
identity to `T`, because a morphism of finite pointed sets can send ordinary elements to the
basepoint. Instead we use the functor `R` that adds a unit to the components of each object. The
components that are lost under a map go to the new component. There are natural transformations from
`R` to the identity and to `T`. The restriction of `T` to `C` is homotopic to the identity.
-/

public section

open CategoryTheory HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory Limits
  MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AreHomotopic IsCartesianEdge IsCocartesianEdge IsCocartesianFibration
  nerveEdge nerveNatTransCylinder)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open SSet.HomotopyCategory (homMk homMk_id)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}

/-- Let `T : c ⟶ y` be a coCartesian edge over the inclusion of the old elements and let `κ` be an
edge over `adjoinLastToId` such that the composite of `T` and `κ` is the identity. If the unit is
final, then `κ` is Cartesian. -/
theorem HasFinalUnit.isCartesianEdge_of_comp_eq_id (h : HasFinalUnit p)
    (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p) {N : FinitePointed.{u}}
    {c y : X _⦋0⦌} {T : Edge c y} {κ : Edge y c} (hT : IsCocartesianLift p T (oldElements N))
    (hκ : EdgeOver p κ (adjoinLastToId.app N)) (hTκ : homMk T ≫ homMk κ = 𝟙 _) :
    IsCartesianEdge p (SSet.yonedaEquiv.symm κ.edge) := by
  obtain ⟨x, u, e, d, he, he', hd, hu⟩ := h.exists_isCartesianEdge_adjoinLastToId hp hop hT.1.source
  obtain ⟨k, hk, τ⟩ := ((isCartesianEdge_iff_isMappingSpaceProduct he.1).1 he' y _ (𝟙 _)
    hκ.source).exists_edge (fun _ ↦ κ) fun _ ↦ by simpa
  have hke : homMk k ≫ homMk e = homMk κ := nonempty_compStruct_iff.1 (τ PUnit.unit)
  refine isCartesianEdge_of_isIso_homMk_comp hk ?_ he.1 he' hke
  let π := homotopyCategoryToBase p
  have H := hop.isSymmetricMonoidalFibration hp
  have hc : π.obj (.mk c) = N := homotopyCategoryToBase_obj_eq_iff.2 hT.1.source
  have hT' : π.IsStronglyCocartesian (oldElements N) (homMk T) := hT.isStronglyCocartesian_homMk
  have hk' : π.IsHomLift (𝟙 (adjoinLast.obj N)) (homMk k) := isHomLift_homMk_iff.2 hk
  have hTk : π.IsStronglyCocartesian (oldElements N) (homMk T ≫ homMk k) := by
    have hTk' : π.IsHomLift (oldElements N) (homMk T ≫ homMk k) := by
      simpa using IsHomLift.comp π (oldElements N) (𝟙 _) (homMk T) (homMk k)
    have hd' := hd.isStronglyCocartesian_homMk
    refine (H.isStronglyCocartesian_iff_adjoinLastToId he.isStronglyCocartesian_homMk hd' _ _
      hTk').2 ⟨?_, ?_⟩
    · rw [Category.assoc, hke, hTκ, oldElements_comp_adjoinLastToId]
      have := IsHomLift.id (p := π) hc
      exact Functor.IsStronglyCocartesian.of_isIso π (𝟙 N) (𝟙 (HomotopyCategory.mk c))
    · -- The last component of the source is the target of a coCartesian map through `⟨0⟩`.
      obtain ⟨o, a, ha⟩ := H.exists_isStronglyCocartesian hc (⟨fun _ ↦ none, rfl⟩ : N ⟶ .obj 0)
      obtain ⟨v, b, hb⟩ := H.exists_isStronglyCocartesian
        (IsHomLift.codomain_eq π (⟨fun _ ↦ none, rfl⟩ : N ⟶ .obj 0) a) (toOne (.obj 0))
      refine isStronglyCocartesian_of_isUnitObject (h.isFinalOverOne hp) (k := a ≫ b) ?_
        ⟨o, b, hb⟩ inferInstance hu
      rw [oldElements_comp_ρ_last]
      infer_instance
  have hk₁ : π.IsStronglyCocartesian (𝟙 (adjoinLast.obj N)) (homMk k) := by
    have : π.IsStronglyCocartesian (oldElements N ≫ 𝟙 (adjoinLast.obj N))
        (homMk T ≫ homMk k) := by rwa [Category.comp_id]
    exact Functor.IsStronglyCocartesian.of_comp (p := π) (f := oldElements N) (φ := homMk T)
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso π (𝟙 (adjoinLast.obj N)) _

omit [X.Quasicategory] in
/-- A homotopy over a morphism has components over this morphism. -/
private theorem edgeOver_homEdge {A : SSet.{u}} {F G : A ⟶ X} (K : SSet.Homotopy F G)
    {M N : FinitePointed.{u}} {f : M ⟶ N} (hK : K.h ≫ p = snd _ _ ≫ nerveEdge f) (a : A _⦋0⦌) :
    EdgeOver p (homEdge K a) f := by
  refine (symm_edge_comp_eq_nerveEdge_iff (homEdge K a) f).1 ?_
  rw [homEdge_yoneda, Category.assoc, hK, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
    Category.id_comp]

omit [X.Quasicategory] in
/-- The identity homotopy. -/
private theorem exists_homotopy_refl {A : SSet.{u}} (F : A ⟶ X) :
    ∃ I : SSet.Homotopy F F, I.h = fst _ _ ≫ F ∧ ∀ a, homMk (homEdge I a) = 𝟙 _ := by
  obtain ⟨I, hI⟩ : ∃ I : SSet.Homotopy F F, I.h = fst _ _ ≫ F :=
    ⟨homotopyOfCylinder _ (by rw [← Category.assoc, ι₀_fst]; exact Category.id_comp F)
      (by rw [← Category.assoc, ι₁_fst]; exact Category.id_comp F), rfl⟩
  refine ⟨I, hI, fun a ↦ ?_⟩
  rw [← homMk_id]
  refine congrArg homMk (Edge.ext (SSet.yonedaEquiv.symm.injective ?_))
  rw [homEdge_yoneda, hI, ← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp,
    HigherToposTheory.yonedaEquiv_symm_id_edge]

private theorem toOne_one : toOne (FinitePointed.obj.{u} 1) = 𝟙 _ := by
  refine Pointed.Hom.ext (funext fun x ↦ ?_)
  rcases x with - | ⟨⟨x⟩⟩
  · rfl
  · exact congrArg (fun i : Fin 1 ↦ some (ULift.up i)) (Subsingleton.elim _ _)

private theorem nerveMap_const_one :
    nerveMap ((Functor.const FinitePointed.{u}).obj (FinitePointed.obj.{u} 1)) =
      SSet.const (ComposableArrows.mk₀ (.obj 1)) := by
  refine SSet.hom_ext fun n ↦ ?_
  ext x
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ rfl

/-- The functor `T` from `X` to the fiber over `⟨1⟩` takes the tensor product of all components.
This is expressed by a functor `R` over `adjoinLast`, a natural transformation `K` from `R` to the
identity over `adjoinLastToId` with Cartesian components, and a natural transformation `L` from `R`
to `T` over `adjoinLastToOne` with coCartesian components. If the unit is final, then `R` adds a
unit to the components of each object. The restriction of `T` to the fiber is homotopic to the
identity. -/
structure IsTotalTensorProduct (p : X ⟶ FinitePointed.nerve.{u}) (T : X ⟶ nerveFiber p (.obj 1))
    {R : X ⟶ X} (K : SSet.Homotopy R (𝟙 X)) (L : SSet.Homotopy R (T ≫ nerveFiberι p _)) :
    Prop where
  adjoinUnit_comp : K.h ≫ p = p ▷ Δ[1] ≫ nerveNatTransCylinder adjoinLastToId
  isCartesianEdge (y : X _⦋0⦌) : IsCartesianEdge p (SSet.yonedaEquiv.symm (homEdge K y).edge)
  tensorProduct_comp : L.h ≫ p = p ▷ Δ[1] ≫ nerveNatTransCylinder adjoinLastToOne
  isCocartesianEdge (y : X _⦋0⦌) : IsCocartesianEdge p (SSet.yonedaEquiv.symm (homEdge L y).edge)
  areHomotopic : AreHomotopic (nerveFiberι p _ ≫ T) (𝟙 _)

/-- If the unit is final, then there is a functor that takes the tensor product of all
components. -/
theorem HasFinalUnit.exists_totalTensorProduct (h : HasFinalUnit p)
    (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p) :
    ∃ (T : X ⟶ nerveFiber p (.obj 1)) (R : X ⟶ X) (K : SSet.Homotopy R (𝟙 X))
      (L : SSet.Homotopy R (T ≫ nerveFiberι p _)), IsTotalTensorProduct p T K L := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  let j := nerveFiberι p (.obj 1)
  have hj : j ≫ p = SSet.const (ComposableArrows.mk₀ (.obj 1)) :=
    pullback.condition.trans (SSet.comp_const _ _)
  have hjc {F G : FinitePointed.{u} ⥤ FinitePointed.{u}} (α : F ⟶ G) :
      j ▷ Δ[1] ≫ p ▷ Δ[1] ≫ nerveNatTransCylinder α = snd _ _ ≫ nerveEdge (α.app (.obj 1)) := by
    have h := lift_const_whiskerRight_nerveNatTransCylinder (p := 𝟙 FinitePointed.nerve.{u}) α
      (y := ComposableArrows.mk₀ (.obj 1)) rfl
    have h' : (SSet.const (ComposableArrows.mk₀ (.obj 1)) :
        nerveFiber p (.obj 1) ⟶ FinitePointed.nerve.{u}) ▷ Δ[1] =
        snd _ _ ≫ lift (SSet.const (ComposableArrows.mk₀ (.obj 1))) (𝟙 _) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [CartesianMonoidalCategory.whiskerRight_fst, Category.assoc,
          CartesianMonoidalCategory.lift_fst]
        exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm
      · rw [CartesianMonoidalCategory.whiskerRight_snd, Category.assoc,
          CartesianMonoidalCategory.lift_snd, Category.comp_id]
    rw [← h, ← comp_whiskerRight_assoc, hj, h', Category.assoc,
      show (𝟙 FinitePointed.nerve.{u}) ▷ (Δ[1] : SSet.{u}) = 𝟙 _ from id_whiskerRight _ _,
      Category.id_comp]
  have h₀ {A : SSet.{u}} {M N : FinitePointed.{u}} (f : M ⟶ N) :
      (ι₀ : A ⟶ _) ≫ snd _ _ ≫ nerveEdge f = SSet.const (ComposableArrows.mk₀ M) := by
    rw [← Category.assoc, ι₀_snd]
    exact const_zero_comp_edge (nerve.edgeMk f) A
  -- The section over the inclusion of the old elements.
  obtain ⟨t, S, hS, hS'⟩ := exists_homotopy_isCocartesianEdge hp j
    (snd _ _ ≫ nerveEdge (oldElements (.obj 1))) (hj.trans (h₀ _).symm)
  obtain ⟨I, hI, hI'⟩ := exists_homotopy_refl j
  have hI₁ {f : FinitePointed.obj.{u} 1 ⟶ .obj 1} (hf : f = 𝟙 _) :
      I.h ≫ p = snd _ _ ≫ nerveEdge f := by
    subst hf
    have h : nerveEdge (𝟙 (FinitePointed.obj.{u} 1)) =
        SSet.const (ComposableArrows.mk₀ (.obj 1)) :=
      (congrArg (fun e : (FinitePointed.nerve.{u}).Edge _ _ ↦ SSet.yonedaEquiv.symm e.edge)
        (nerve.edgeMk_id (FinitePointed.obj.{u} 1))).trans
        (HigherToposTheory.yonedaEquiv_symm_id_edge _)
    rw [hI, Category.assoc, hj, h]
    exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm
  obtain ⟨K₀, hK₀, hK₀'⟩ := exists_homotopy_of_comp hp S I (g := adjoinLastToId.app (.obj 1)) hS
    (hI₁ (oldElements_comp_adjoinLastToId _)) hS'
  obtain ⟨M, hM, hM'⟩ := exists_homotopy_of_comp hp S I (g := adjoinLastToOne.app (.obj 1)) hS
    (hI₁ ((oldElements_comp_adjoinLastToOne _).trans toOne_one)) hS'
  have hjm : Mono j := by
    have : Mono (SSet.const (ComposableArrows.mk₀ (.obj 1)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) :=
        ⟨fun f g _ ↦ stdSimplex.isTerminalObj₀.hom_ext f g⟩
    exact inferInstanceAs (Mono (pullback.fst p _))
  obtain ⟨R, K, hR, hK, hK'⟩ := h.exists_unitExtension hp hop j K₀
    (hK₀.trans (hjc adjoinLastToId).symm) fun c ↦
      h.isCartesianEdge_of_comp_eq_id hp hop ⟨edgeOver_homEdge S hS c, hS' c⟩
        (edgeOver_homEdge K₀ hK₀ c) ((hK₀' c).trans (hI' c))
  subst hR
  have hR : R ≫ p = p ≫ nerveMap adjoinLast := by
    rw [← K.h₀, Category.assoc, hK, ← Category.assoc, ι₀_comp, Category.assoc,
      HigherToposTheory.ι₀_nerveNatTransCylinder]
  obtain ⟨G, L, hL, hL'⟩ := exists_homotopy_isCocartesianEdge hp R
    (p ▷ Δ[1] ≫ nerveNatTransCylinder adjoinLastToOne) (by
      rw [hR, ← Category.assoc, ι₀_comp, Category.assoc,
        HigherToposTheory.ι₀_nerveNatTransCylinder])
  obtain ⟨T, rfl⟩ : ∃ T : X ⟶ nerveFiber p (.obj 1), T ≫ nerveFiberι p _ = G := by
    have hG : G ≫ p = SSet.const (ComposableArrows.mk₀ (.obj 1)) := by
      rw [← L.h₁, Category.assoc, hL, ← Category.assoc, ι₁_comp, Category.assoc,
        HigherToposTheory.ι₁_nerveNatTransCylinder, nerveMap_const_one]
      exact SSet.comp_const _ _
    exact ⟨pullback.lift G (stdSimplex.isTerminalObj₀.from _) (hG.trans (SSet.comp_const _ _).symm),
      pullback.lift_fst _ _ _⟩
  refine ⟨T, R, K, L, hK, hK', hL, hL', ?_⟩
  -- Compare `M` with the restriction of `L` to the fiber.
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : SSet.Homotopy (j ≫ R) (j ≫ T ≫ j), L₁.h = j ▷ _ ≫ L.h :=
    ⟨homotopyOfCylinder _ (by rw [← Category.assoc, ι₀_comp, Category.assoc, L.h₀])
      (by rw [← Category.assoc, ι₁_comp, Category.assoc, L.h₁]), rfl⟩
  have hL₂ (c) : homEdge L₁ c = homEdge L (j.app (op ⦋0⦌) c) := by
    refine Edge.ext (SSet.yonedaEquiv.symm.injective ?_)
    rw [homEdge_yoneda, homEdge_yoneda, hL₁, ← Category.assoc,
      CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
  obtain ⟨D, hD, hD'⟩ := exists_homotopy_over_of_isCocartesianEdge hp M L₁
    (hM.trans ((hjc adjoinLastToOne).symm.trans (by rw [hL₁, Category.assoc, hL])))
    fun c ↦ hL₂ c ▸ hL' _
  have hD₁ : D.h ≫ p = SSet.const (ComposableArrows.mk₀ (.obj 1)) := by
    rw [hD, hj]
    exact SSet.comp_const _ _
  obtain ⟨D', hD''⟩ : ∃ D' : SSet.Homotopy (j ≫ T) (𝟙 _), D'.h ≫ j = D.h := by
    let l : nerveFiber p (.obj 1) ⊗ Δ[1] ⟶ nerveFiber p (.obj 1) :=
      pullback.lift D.h (stdSimplex.isTerminalObj₀.from _) (hD₁.trans (SSet.comp_const _ _).symm)
    have hl : l ≫ j = D.h := pullback.lift_fst _ _ _
    refine ⟨homotopyOfCylinder l ?_ ?_, hl⟩
    · rw [← cancel_mono j, Category.assoc, hl, D.h₀]
      rfl
    · rw [← cancel_mono j, Category.assoc, hl, D.h₁]
      rfl
  refine HigherToposTheory.SliceClassification.areHomotopic_of_homotopy D' fun c ↦ ?_
  refine (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
    (nonempty_invStruct_of_nerveFiber_edge _ ?_)
  have hc : SSet.yonedaEquiv.symm (j.app (op ⦋1⦌) (homEdge D' c).edge) =
      SSet.yonedaEquiv.symm (homEdge D c).edge := by
    rw [← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, homEdge_yoneda, Category.assoc, hD'']
  rw [hc]
  obtain ⟨τ⟩ := nonempty_compStruct_iff.2 (hD' c)
  refine (isCocartesianEdge_iff_of_compStruct τ (hL₂ c ▸ hL' _)).2 ?_
  obtain ⟨σ⟩ := nonempty_compStruct_iff.2 (hM' c)
  refine (isCocartesianEdge_iff_of_compStruct σ (hS' c)).2 ?_
  have : IsIso (homMk (homEdge I c)) := by
    rw [hI' c]
    infer_instance
  exact isCocartesianEdge_of_isIso_homMk p (homEdge I c)

end HigherAlgebra.Operad
