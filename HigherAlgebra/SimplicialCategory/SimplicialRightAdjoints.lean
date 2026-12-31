module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter1.EnrichedDiagramFree
import HigherToposTheory.Chapter1.BousfieldLocalEquivalences
import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint

/-!
# Right adjoints of simplicial functors

Let `F` be a simplicial functor from `A` to `B`. For every object `b` of `B`, let `e b` be a
morphism from `F (R₀ b)` to `b` such that composition with `e b` is an isomorphism from the mapping
space of `a` and `R₀ b` to the mapping space of `F a` and `b`. Then `R₀` is the map on objects of a
simplicial functor `rightAdjoint` from `B` to `A`. If the mapping spaces are Kan complexes, then the
coherent nerve of `rightAdjoint` has a left adjoint.
-/

public section

open CategoryTheory EnrichedCategory HigherToposTheory MonoidalCategory SSet

universe u v

namespace HigherAlgebra.SimplicialCategory

noncomputable section

variable {A B : Type v} [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B]
  (F : EnrichedFunctor SSet.{u} A B)

/-- A simplicial functor is compatible with postcomposition. -/
theorem eHomWhiskerLeft_map (x : A) {y z : A}
    (f : ForgetEnrichment.of SSet.{u} y ⟶ ForgetEnrichment.of SSet.{u} z) :
    eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} x) f ≫ F.map x z = F.map x y ≫
      eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} (F.obj x)) (F.forget.map f) := by
  let p : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z) := ForgetEnrichment.homTo SSet.{u} f
  change ((ρ_ (x ⟶[SSet.{u}] y)).inv ≫ _ ◁ p ≫ eComp SSet.{u} x y z) ≫ F.map x z =
    F.map x y ≫ (ρ_ _).inv ≫ _ ◁ (p ≫ F.map y z) ≫ eComp SSet.{u} (F.obj x) (F.obj y) (F.obj z)
  simp only [Category.assoc, F.map_comp, rightUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, tensorHom_def', MonoidalCategory.whiskerLeft_comp]

/-- A simplicial functor is compatible with precomposition. -/
theorem eHomWhiskerRight_map {x y : A}
    (f : ForgetEnrichment.of SSet.{u} x ⟶ ForgetEnrichment.of SSet.{u} y) (z : A) :
    eHomWhiskerRight SSet.{u} f (ForgetEnrichment.of SSet.{u} z) ≫ F.map x z = F.map y z ≫
      eHomWhiskerRight SSet.{u} (F.forget.map f) (ForgetEnrichment.of SSet.{u} (F.obj z)) := by
  let p : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y) := ForgetEnrichment.homTo SSet.{u} f
  change ((λ_ (y ⟶[SSet.{u}] z)).inv ≫ p ▷ _ ≫ eComp SSet.{u} x y z) ≫ F.map x z =
    F.map y z ≫ (λ_ _).inv ≫ (p ≫ F.map x y) ▷ _ ≫ eComp SSet.{u} (F.obj x) (F.obj y) (F.obj z)
  simp only [Category.assoc, F.map_comp, leftUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, tensorHom_def, comp_whiskerRight]

namespace UniversalCounit

variable (R₀ : B → A)
  (e : ∀ b : B, ForgetEnrichment.of SSet.{u} (F.obj (R₀ b)) ⟶ ForgetEnrichment.of SSet.{u} b)

/-- Apply `F` and compose with `e b`. If `R₀` is the map on objects of a simplicial functor, then
this is the map `HigherToposTheory.SplitUniverseQuillen.counitMate`. Here only the values of the
right adjoint on objects are given. -/
@[expose]
def comparison (a : A) (b : B) : (a ⟶[SSet.{u}] R₀ b) ⟶ (F.obj a ⟶[SSet.{u}] b) :=
  F.map a (R₀ b) ≫ eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} (F.obj a)) (e b)

/-- Naturality of `comparison` in the first variable. -/
theorem eHomWhiskerRight_comparison {a a' : A}
    (f : ForgetEnrichment.of SSet.{u} a ⟶ ForgetEnrichment.of SSet.{u} a') (b : B) :
    eHomWhiskerRight SSet.{u} f (ForgetEnrichment.of SSet.{u} (R₀ b)) ≫ comparison F R₀ e a b =
      comparison F R₀ e a' b ≫
        eHomWhiskerRight SSet.{u} (F.forget.map f) (ForgetEnrichment.of SSet.{u} b) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (eHomWhiskerRight_map F f _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (eHom_whisker_exchange SSet.{u} (F.forget.map f) (e b)).symm).trans
        (Category.assoc _ _ _).symm)))

/-- Compatibility of `comparison` with composition. -/
theorem eComp_comparison (a a' : A) (b : B) :
    eComp SSet.{u} a a' (R₀ b) ≫ comparison F R₀ e a b =
      (F.map a a' ⊗ₘ comparison F R₀ e a' b) ≫ eComp SSet.{u} (F.obj a) (F.obj a') b := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (F.map_comp a a' (R₀ b))).trans
    ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (_ ≫ ·) (eComp_eHomWhiskerLeft SSet.{u}
    (ForgetEnrichment.of SSet.{u} (F.obj a)) (ForgetEnrichment.of SSet.{u} (F.obj a')) (e b))).trans
      ?_
  exact tensorHom_comp_whiskerLeft_assoc _ _ _ _

/-- The identity corresponds to the counit. -/
theorem eId_comparison (b : B) : eId SSet.{u} (R₀ b) ≫ comparison F R₀ e (R₀ b) b =
    ForgetEnrichment.homTo SSet.{u} (e b) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (F.map_id (R₀ b))).trans ?_)
  exact (HigherToposTheory.eHomEquiv_comp_eHomWhiskerLeft (V := SSet.{u}) (𝟙 _) (e b)).symm.trans
    (congrArg (eHomEquiv SSet.{u}) (Category.id_comp (e b)))

variable [∀ a b, IsIso (comparison F R₀ e a b)]

/-- The map of mapping spaces of the right adjoint. -/
def rightAdjointMap (b b' : B) : (b ⟶[SSet.{u}] b') ⟶ (R₀ b ⟶[SSet.{u}] R₀ b') :=
  CategoryStruct.comp (Y := F.obj (R₀ b) ⟶[SSet.{u}] b')
    (eHomWhiskerRight SSet.{u} (e b) (ForgetEnrichment.of SSet.{u} b'))
    (inv (comparison F R₀ e (R₀ b) b'))

/-- The comparison map sends the image of a morphism under the right adjoint to its precomposition
with the counit. -/
theorem rightAdjointMap_comp_comparison (b b' : B) :
    rightAdjointMap F R₀ e b b' ≫ comparison F R₀ e (R₀ b) b' =
      eHomWhiskerRight SSet.{u} (e b) (ForgetEnrichment.of SSet.{u} b') :=
  (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (IsIso.inv_hom_id (comparison F R₀ e (R₀ b) b'))).trans (Category.comp_id _))

/-- The simplicial functor that is right adjoint to `F`. -/
@[expose]
def rightAdjoint : EnrichedFunctor SSet.{u} B A where
  obj := R₀
  map := rightAdjointMap F R₀ e
  map_id b := by
    refine (cancel_mono (comparison F R₀ e (R₀ b) b)).1 ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) (rightAdjointMap_comp_comparison F R₀ e b b)).trans
      (Eq.trans ?_ (eId_comparison F R₀ e b).symm)
    exact (HigherToposTheory.eHomEquiv_comp_eHomWhiskerRight (V := SSet.{u})
      (e b) (𝟙 _)).symm.trans (congrArg (eHomEquiv SSet.{u}) (Category.comp_id (e b)))
  map_comp b b' b'' := by
    refine (cancel_mono (comparison F R₀ e (R₀ b) b'')).1 ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) (rightAdjointMap_comp_comparison F R₀ e b b'')).trans ?_
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (eComp_comparison F R₀ e (R₀ b) (R₀ b') b'')).symm.trans
      (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ ((congrArg (· ≫ _) (tensorHom_comp_tensorHom _ _ _ _)).symm.trans
      (Category.assoc _ _ _))
    refine Eq.trans ?_ (congrArg (fun t ↦ (_ ⊗ₘ t) ≫ _)
      (rightAdjointMap_comp_comparison F R₀ e b' b'')).symm
    refine Eq.trans ?_ ((congrArg (· ≫ _) (tensorHom_def _ _)).trans (Category.assoc _ _ _)).symm
    refine (eComp_eHomWhiskerRight SSet.{u} (e b) (ForgetEnrichment.of SSet.{u} b')
      (ForgetEnrichment.of SSet.{u} b'')).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (eHomWhiskerLeft_whiskerRight_eComp
      (X := ForgetEnrichment.of SSet.{u} (F.obj (R₀ b))) (Z := ForgetEnrichment.of SSet.{u} b'')
        (e b')))
    refine Eq.trans ?_ (comp_whiskerRight_assoc _ _ _ _)
    exact congrArg (· ▷ _ ≫ _)
      ((rightAdjointMap_comp_comparison F R₀ e b b').symm.trans (Category.assoc _ _ _).symm)

/-- The unit is universal. -/
theorem exists_unit : ∃ i : ∀ a : A, 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] R₀ (F.obj a)), ∀ a b,
    IsIso ((rightAdjoint F R₀ e).map (F.obj a) b ≫ eHomWhiskerRight SSet.{u}
      (ForgetEnrichment.homOf SSet.{u} (i a)) (ForgetEnrichment.of SSet.{u} (R₀ b))) := by
  refine ⟨fun a ↦ eId SSet.{u} (F.obj a) ≫ inv (comparison F R₀ e a (F.obj a)), fun a b ↦ ?_⟩
  let i : ForgetEnrichment.of SSet.{u} a ⟶ ForgetEnrichment.of SSet.{u} (R₀ (F.obj a)) :=
    ForgetEnrichment.homOf SSet.{u} (eId SSet.{u} (F.obj a) ≫ inv (comparison F R₀ e a (F.obj a)))
  have h : F.forget.map i ≫ e (F.obj a) = 𝟙 _ := by
    refine (eHomEquiv SSet.{u}).injective ?_
    refine (HigherToposTheory.eHomEquiv_comp_eHomWhiskerLeft (V := SSet.{u}) _ _).trans ?_
    change ((_ ≫ inv _) ≫ F.map _ _) ≫ _ = eId SSet.{u} (F.obj a)
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (IsIso.inv_hom_id (comparison F R₀ e a (F.obj a)))).trans
      (Category.comp_id _)
  let t : (F.obj a ⟶[SSet.{u}] b) ⟶ (a ⟶[SSet.{u}] R₀ b) := rightAdjointMap F R₀ e (F.obj a) b ≫
    eHomWhiskerRight SSet.{u} i (ForgetEnrichment.of SSet.{u} (R₀ b))
  suffices h' : t ≫ comparison F R₀ e a b = 𝟙 _ from
    have : IsIso t := IsIso.of_isIso_fac_right h'
    this
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (eHomWhiskerRight_comparison F R₀ e i b)).trans ((Category.assoc _ _ _).symm.trans ?_))
  refine (congrArg (· ≫ _) (rightAdjointMap_comp_comparison F R₀ e (F.obj a) b)).trans ?_
  exact (eHomWhiskerRight_comp SSet.{u} _ _ _).symm.trans ((congrArg
    (fun t ↦ eHomWhiskerRight SSet.{u} t (ForgetEnrichment.of SSet.{u} b)) h).trans
      (eHomWhiskerRight_id SSet.{u} _ _))

/-- The coherent nerve of the right adjoint has a left adjoint. -/
theorem exists_isQuasicategoryLeftAdjoint {A B : SmallSimplicialCategory.{u}}
    (hA : ∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex) (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (F : EnrichedFunctor SSet.{u} A B) (R₀ : B → A)
    (e : ∀ b : B, ForgetEnrichment.of SSet.{u} (F.obj (R₀ b)) ⟶ ForgetEnrichment.of SSet.{u} b)
    [∀ a b, IsIso (comparison F R₀ e a b)] :
    ∃ L, IsQuasicategoryLeftAdjoint L
      (simplicialNerveFunctor.map (show B ⟶ A from rightAdjoint F R₀ e)) := by
  obtain ⟨i, hi⟩ := exists_unit F R₀ e
  exact (CocompletionInclusionAdjoint.exists_quasicategoryLeftAdjoint_of_simplicialUniversalUnits
    (A := A) (B := B) (rightAdjoint F R₀ e) F.obj i fun a b ↦
      have := hi a b
      MorphismProperty.of_isIso _
        ((rightAdjoint F R₀ e).map (F.obj a) b ≫ eHomWhiskerRight SSet.{u}
          (ForgetEnrichment.homOf SSet.{u} (i a)) (ForgetEnrichment.of SSet.{u} (R₀ b)))).imp
    fun _ h ↦ h.1

end UniversalCounit

end

end HigherAlgebra.SimplicialCategory
