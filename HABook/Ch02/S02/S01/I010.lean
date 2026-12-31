module

public import HASpec.Ch02.S02.S01.I010
import HABook.Ch02.S02.S01.I008
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.FiberwiseClass
import HigherAlgebra.Operad.FullSubcategoryFiber
import HigherAlgebra.Operad.HomotopySymmetricMonoidal
import HigherAlgebra.Operad.MonoidalLocalization
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.HomotopyCategoryFiber
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Stable.HeartNerve

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
  HigherAlgebra.Stable Opposite SSet
open HigherAlgebra.FinitePointed (collapse)
open HigherToposTheory (AdjunctionUnitTransformation AreHomotopic IsCocartesianEdge
  IsCocartesianFibration IsLocalizationEndofunctor baseChangeMap fullSubcategory
  fullSubcategory_quasicategory isQuasicategoryLeftAdjoint_iff_exists_unitTransformation)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped MonoidalCategory Simplicial

universe u

namespace HABook

/-- An object of the fiber over `T` lies in the connective part if and only if it lies
in `A T`. -/
private theorem connective_iff {X O : SSet.{u}} [X.Quasicategory] [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O}
    (hp : IsCocartesianFibration p) (hq : IsInfinityOperad (p ≫ r))
    {A : ∀ T, ObjectProperty (strictFiber p T).HomotopyCategory} (hs : IsFiberwiseStable r p A)
    (hA : ∀ T, r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      (A T).IsClosedUnderIsomorphisms) {T : O _⦋0⦌}
    (hT : r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1))
    (c : (strictFiber p T) _⦋0⦌) :
    (∀ (y : X _⦋0⦌) (e : Edge ((Limits.pullback.fst p (SSet.const T)).app (op ⦋0⦌) c) y),
      IsInertEdge (p ≫ r) (SSet.yonedaEquiv.symm e.edge) →
        ∀ (T' : O _⦋0⦌) (c' : (strictFiber p T') _⦋0⦌),
          r.app (op ⦋0⦌) T' = ComposableArrows.mk₀ (FinitePointed.obj 1) →
            (Limits.pullback.fst p (SSet.const T')).app (op ⦋0⦌) c' = y →
              A T' (HomotopyCategory.mk c')) ↔ A T (HomotopyCategory.mk c) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have := hs.isClosedUnderIsomorphisms_fiberwiseProperty hA
  exact (directSums_fiberwiseProperty_iff hq.1).symm.trans
    (((isRepleteClass_fiberClass (p := p ≫ r) (fiberwiseProperty r A)).directSums_iff_of_one
      ((congrArg (r.app (op ⦋0⦌)) (strictFiber_over c)).trans hT)).trans
        (fiberClass_fiberwiseProperty_iff hT c))

/-- The reflection onto the direct sums of the local objects, for a subcomplex `D` that is only
equal to the subcomplex of these sums. -/
private theorem reflection {X O : SSet.{u}} [X.Quasicategory] [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O} (hr : IsInfinityOperad r)
    (hp : IsCocartesianFibration p) (hq : IsInfinityOperad (p ≫ r))
    {L : ∀ T : O _⦋0⦌, strictFiber p T ⟶ strictFiber p T} (h : IsCompatibleFamily r p L)
    (hL : ∀ T, r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      IsLocalizationEndofunctor (L T)) {D : X.Subcomplex}
    (hD : D = fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L))) :
    (∃ _ : (D : SSet.{u}).Quasicategory,
      IsCocartesianFibration (D.ι ≫ p) ∧ IsInfinityOperad ((D.ι ≫ p) ≫ r)) ∧
    (∃ (F : X ⟶ D) (α : AdjunctionUnitTransformation F D.ι),
      F ≫ D.ι ≫ p = p ∧ α.h ≫ p = CartesianMonoidalCategory.fst _ _ ≫ p ∧ α.IsUnit) ∧
    ∀ (F : X ⟶ D) (α : AdjunctionUnitTransformation F D.ι),
      F ≫ D.ι ≫ p = p ∧ α.h ≫ p = CartesianMonoidalCategory.fst _ _ ≫ p ∧ α.IsUnit →
        (F ≫ D.ι ≫ p = p ∧ IsOperadMap (p ≫ r) ((D.ι ≫ p) ≫ r) F ∧
          ∀ e, IsCocartesianEdge p e → IsCocartesianEdge (D.ι ≫ p) (e ≫ F)) ∧
        ∀ T, r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) →
          ∀ h : (F ≫ D.ι) ≫ p = p, AreHomotopic (baseChangeMap h (SSet.const T)) (L T) := by
  subst hD
  have := fullSubcategory_quasicategory (directSums (p ≫ r) (IsLocalObject r L))
  refine ⟨⟨this, h.isCocartesianFibration hr hp hq hL, h.isInfinityOperad hr hp hq hL⟩,
    h.exists_reflection hr hp hq hL, ?_⟩
  rintro F α ⟨hF, hαp, hα⟩
  have hF' := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F _).2 ⟨α, hα⟩
  exact ⟨⟨hF, h.isOperadMap_reflector hr hp hq hL hF' hF,
    fun _ ↦ h.isCocartesianEdge_comp hr hp hq hL hF' hF⟩,
    fun T hT _ ↦ h.areHomotopic_restriction hr hp hq hL α hαp hα hT
      (Limits.pullback.lift_fst _ _ _)⟩

section

variable {X : SSet.{u}} [X.Quasicategory] {e : X ⟶ FinitePointed.nerve.{u}}
  {a b : X.HomotopyCategory} {φ : a ⟶ b}

private theorem over_iff {M N : FinitePointed.{u}} {f : M ⟶ N} :
    (∃ ε : Edge (HomotopyCategory.objEquiv a) (HomotopyCategory.objEquiv b),
      φ = HomotopyCategory.homMk ε ∧ e.app (op ⦋1⦌) ε.edge = ComposableArrows.mk₁ f) ↔
        (homotopyCategoryToBase e).IsHomLift f φ := by
  constructor
  · rintro ⟨ε, rfl, hε⟩
    exact isHomLift_homMk_iff.2 hε
  · intro h
    obtain ⟨ε, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ
    exact ⟨ε, rfl, isHomLift_homMk_iff.1 h⟩

private theorem cocartesian_iff (he : IsCocartesianFibration e) :
    (∃ ε : Edge (HomotopyCategory.objEquiv a) (HomotopyCategory.objEquiv b),
      φ = HomotopyCategory.homMk ε ∧
        IsCocartesianEdge e (SSet.yonedaEquiv.symm ε.edge)) ↔
      (homotopyCategoryToBase e).IsStronglyCocartesian ((homotopyCategoryToBase e).map φ) φ := by
  constructor
  · rintro ⟨ε, rfl, hε⟩
    exact IsCocartesianLift.isStronglyCocartesian_homMk
      ⟨isHomLift_homMk_iff.1 (Functor.IsHomLift.map _), hε⟩
  · intro h
    obtain ⟨ε, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ
    exact ⟨ε, rfl, ((isStronglyCocartesian_homMk_iff he).1 h).2⟩

end

/-- Higher Algebra, Example 2.2.1.10. -/
theorem truncatedConnectiveMonoidal : HASpec.truncatedConnectiveMonoidal.{u} := by
  intro X _ q hq A B hAB C i truncated D structureMap underlying
  let T : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  have hS : IsStable C := (hAB.1 T rfl).1
  have hT : IsTStructure (A T) (B T) := (hAB.1 T rfl).2
  have hs : IsFiberwiseStable (𝟙 _) q A := fun N T' T U g f hT hf ↦
    (hAB.2.2 N T' T U g f hT hf).imp fun _ h ↦ ⟨isTensorFunctor_iff.2 h.1, h.2⟩
  have hP := connective_iff (T := T) hq.1 hq.2 hs (fun T hT ↦ (hAB.1 T hT).2.1) rfl
  obtain ⟨⟨qE, hE⟩, h8⟩ :=
    truncationsCompatible FinitePointed.nerve.{u} X (𝟙 _) q isInfinityOperad_id hq A B hAB
  -- The truncations of the connective part, as functors on the fiber over `⟨1⟩`.
  let tr (n : ℤ) (τ : strictFiber (i ≫ q) T ⟶ strictFiber (i ≫ q) T) : Prop :=
    ∃ t : C ⟶ (fullSubcategory C (shift (B T) n) : SSet.{u}),
      HigherToposTheory.IsQuasicategoryLeftAdjoint t (fullSubcategory C (shift (B T) n)).ι ∧
        τ ≫ baseChangeMap rfl (SSet.const T) =
          baseChangeMap rfl (SSet.const T) ≫ t ≫ (fullSubcategory C _).ι
  have h8' (n : ℤ) (τ : ∀ T, strictFiber (i ≫ q) T ⟶ strictFiber (i ≫ q) T) (h : tr n (τ T)) :=
    (h8 n).2 τ fun T' hT' ↦ by
      obtain rfl : T' = T := hT'
      exact h
  have key (n : ℤ) : ∃ τ : ∀ T, strictFiber (i ≫ q) T ⟶ strictFiber (i ≫ q) T, tr n (τ T) := by
    classical
    obtain ⟨τ, h⟩ := (h8 n).1 T rfl
    exact ⟨Function.update (fun _ ↦ 𝟙 _) T τ, by rwa [Function.update_self]⟩
  let cls (n : ℤ) (x : (_ : SSet.{u}) _⦋0⦌) : Prop := ∃ c ∈ (truncated n).obj (op ⦋0⦌),
    (Limits.pullback.fst q (SSet.const T)).app (op ⦋0⦌) c = i.app (op ⦋0⦌) x
  have hcls (n : ℤ) (τ : ∀ T, strictFiber (i ≫ q) T ⟶ strictFiber (i ≫ q) T) (h : tr n (τ T)) :
      IsLocalObject (𝟙 _) τ = cls n :=
    funext fun x ↦ propext (isLocalObject_fullSubcategory_iff (fun _ ↦ Iff.rfl) hP
      ((h8' n τ h).1 T rfl).2 x)
  have hc (n : ℤ) (τ : ∀ T, strictFiber (i ≫ q) T ⟶ strictFiber (i ≫ q) T) (h : tr n (τ T)) :
      IsCompatibleFamily (𝟙 _) (i ≫ q) τ := fun N T' T U g f hT hf ↦
    ((h8' n τ h).2 N T' T U g f hT hf).imp fun _ ↦ And.imp_left isTensorFunctor_iff.2
  have hD (n : ℤ) : IsRepleteClass ((i ≫ q) ≫ 𝟙 _) (cls n) := by
    obtain ⟨τ, h⟩ := key n
    rw [← hcls n τ h]
    exact (hc n τ h).isRepleteClass isInfinityOperad_id hE.1 hE.2 fun T hT ↦
      ((h8' n τ h).1 T hT).1
  have h9 (n : ℤ) (τ : ∀ T, strictFiber (i ≫ q) T ⟶ strictFiber (i ≫ q) T) (h : tr n (τ T)) :=
    reflection isInfinityOperad_id hE.1 hE.2 (hc n τ h) (fun T hT ↦ ((h8' n τ h).1 T hT).1)
      (D := D n) (congrArg (fun D ↦ fullSubcategory _ (directSums ((i ≫ q) ≫ 𝟙 _) D))
        (hcls n τ h).symm)
  refine ⟨fun n ↦ ⟨fun τ h ↦ (h8' n τ h).2, ?_, ?_, qE, ?_, fun F α hF ↦ ⟨?_, fun h τ hτ ↦ ?_⟩⟩,
    ?_, ?_, fun U hU ↦ ?_⟩
  · obtain ⟨τ, h⟩ := key n
    exact (h9 n τ h).1
  · exact exists_isPullback_directSums (r := 𝟙 _) rfl (fun c h ↦ (hP c).2 h.1) (hD n)
      fun _ ↦ Iff.rfl
  · obtain ⟨τ, h⟩ := key n
    exact (h9 n τ h).2.1
  · obtain ⟨τ, h⟩ := key n
    exact ((h9 n τ h).2.2 F α hF).1
  · classical
    have h' := (h9 n (Function.update (fun _ ↦ 𝟙 _) T τ)
      (by rwa [Function.update_self])).2.2 F α hF
    have h'' := h'.2 T rfl h
    rwa [Function.update_self] at h''
  · exact congrArg (fun R ↦ fullSubcategory C (A T ⊓ R)) (shift_zero hS hT.2.1)
  · have h : truncated 0 = fullSubcategory C (A T ⊓ B T) :=
      congrArg (fun R ↦ fullSubcategory C (A T ⊓ R)) (shift_zero hS hT.2.1)
    rw [h]
    exact hT.categoricalEquivalences_nerveAdjunction_unit hS
  · have qC : (truncated 0 : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    obtain ⟨τ, h⟩ := key 0
    obtain ⟨qD, hD₁, hD₂⟩ := (h9 0 τ h).1
    have hD₂ : IsInfinityOperad (structureMap 0) := hD₂
    obtain ⟨mon, sym, ⟨m⟩⟩ := hD₂.exists_symmetricCategory hD₁ hU.2
    have hne (s : (D 0 : SSet.{u}).HomotopyCategory)
        (x : (truncated 0 : SSet.{u}).HomotopyCategory) :
        Nonempty (s ⟶ (mapHomotopyCategory U).obj x) := by
      obtain ⟨t, k, hk⟩ := (hD₂.isSymmetricMonoidalFibration hD₁).exists_lift s
        (collapse ((homotopyCategoryToBase (structureMap 0)).obj s))
      have ht := IsHomLift.codomain_eq (homotopyCategoryToBase (structureMap 0))
        (collapse ((homotopyCategoryToBase (structureMap 0)).obj s)) k
      obtain ⟨y, rfl⟩ := (isFiberInclusion_mapHomotopyCategory hU.2).exists_obj_eq ht
      induction x using HomotopyCategory.rec with | mk x => ?_
      induction y using HomotopyCategory.rec with | mk y => ?_
      obtain ⟨z, hz⟩ := hS.1
      obtain ⟨a⟩ := nonempty_edge_of_isZero_right hz y.val
      obtain ⟨b⟩ := nonempty_edge_of_isZero_left hz x.val
      obtain ⟨c, -⟩ := exists_compStruct a b
      obtain ⟨d, -⟩ := exists_fullSubcategory_edge (x := y) (y := x) c
      exact ⟨k ≫ (mapHomotopyCategory U).map (HomotopyCategory.homMk d)⟩
    obtain ⟨M, η, h₁, h₂, h₃⟩ := m.exists_total hne
    refine ⟨mon, sym, M, η, fun N f g hfg s x y a b ha hb ↦ ?_, fun s x y a b ha hb hac hbc ↦
      (cocartesian_iff hD₁).2 (h₂ s x y a b (over_iff.1 ha) (over_iff.1 hb)
        ((cocartesian_iff hD₁).1 hac) ((cocartesian_iff hD₁).1 hbc)), fun N s hs ↦ ?_⟩
    · obtain ⟨h, hk, hφ, hβ, hα⟩ := h₁ N f g hfg s x y a b (over_iff.1 ha) (over_iff.1 hb)
      exact ⟨over_iff.2 h, hk, hφ, hβ, fun h hf hg z c hc ↦ hα h hf hg z c (over_iff.1 hc)⟩
    · obtain rfl : (homotopyCategoryToBase (structureMap 0)).obj s = N :=
        have := over_iff.1 hs
        IsHomLift.domain_eq _ (𝟙 N) (𝟙 s)
      obtain ⟨h, hc, hk, ha⟩ := h₃ s
      exact ⟨over_iff.2 h, fun _ ↦ (cocartesian_iff hD₁).2 hc, hk,
        fun f x a h ↦ ha f x a (over_iff.1 h)⟩

end HABook
