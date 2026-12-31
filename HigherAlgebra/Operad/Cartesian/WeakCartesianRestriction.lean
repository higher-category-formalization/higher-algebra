module

public import HigherAlgebra.Operad.Cartesian.CartesianMonoidal
public import HigherAlgebra.Operad.Cartesian.TotalTensorProduct
public import HigherAlgebra.Operad.Cartesian.WeakCartesianStructures
public import HigherToposTheory.Chapter4.FiniteProductDiagrams
public import HigherToposTheory.Chapter6.FiniteLimitCompletionRestriction
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.Limits.ProductsOfComponents
import HigherAlgebra.Operad.Cartesian.CanonicalStructure
import HigherAlgebra.Operad.Cartesian.WeakCartesianHomotopyCategory
import HigherAlgebra.Operad.HomotopySymmetricMonoidal
import HigherAlgebra.Quasicategories.AdjointableSquares
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategories.TransformationComponents
import HigherAlgebra.Quasicategory.FunctorSubcategories
import HigherAlgebra.Quasicategory.PrecompositionHomotopies
import HigherAlgebra.Quasicategory.TransportFamilies
import HigherToposTheory.Chapter6.LocalicLeftRestrictionInputs
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter6.FunctorFamilies
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Restriction of weak Cartesian structures

Let `p : X ⟶ N(Fin∗)` be a Cartesian symmetric monoidal ∞-category and let `C` be its fiber over
`⟨1⟩`. We show that restriction to `C` is an equivalence from the ∞-category of weak Cartesian
structures `X ⟶ D` to the ∞-category of functors `C ⟶ D` that preserve finite products
(`categoricalEquivalences_restrictFunctors_nerveFiberι`).

The inverse is composition with the functor `T : X ⟶ C` that takes the tensor product of all
components. A weak Cartesian structure `F` is determined by its restriction to `C`, because it
inverts the natural transformations from the functor that adds a unit to the components to the
identity and to `T`.
-/

public section

open CategoryTheory HigherAlgebra.FinitePointed HigherAlgebra.Quasicategories
  HigherAlgebra.Quasicategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianFibration PreservesFiniteProductDiagrams)
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors restrictFunctors_ι
  restrictFunctors_ι_assoc)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk homMk_id)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X D : SSet.{u}} [X.Quasicategory] [D.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}
  {F : X ⟶ D} {T : X ⟶ nerveFiber p (.obj 1)} {R : X ⟶ X} {K : SSet.Homotopy R (𝟙 X)}
  {L : SSet.Homotopy R (T ≫ nerveFiberι p _)}

/-- A weak Cartesian structure carries units to final objects. -/
theorem IsWeakCartesianStructure.isFinal_of_isUnitObject (hF : IsWeakCartesianStructure p F)
    {t : X.HomotopyCategory} (ht : IsUnitObject (homotopyCategoryToBase p) t) :
    IsFinal D (HomotopyCategory.objEquiv ((mapHomotopyCategory F).obj t)) := by
  obtain ⟨hp, hop⟩ := hF.2.1
  obtain ⟨s, k, hk⟩ := ht
  obtain ⟨hF₁, hF₂⟩ := (isWeakCartesianStructure_iff_homotopyCategory hp hop).1 hF
  have := hF₂ k hk
  have hs := (isOperadMonoid_iff_homotopyCategory hp).1 hF₁ (.obj 0) s
    (fun i ↦ i.down.elim0) (fun i ↦ i.down.elim0)
    (IsHomLift.domain_eq (homotopyCategoryToBase p) (toOne (.obj 0)) k) fun i ↦ i.down.elim0
  have : ExhibitsProduct fun i : ULift.{u} (Fin 0) ↦
      (i.down.elim0 : (mapHomotopyCategory F).obj t ⟶ (mapHomotopyCategory F).obj t) :=
    hs.of_iso (asIso ((mapHomotopyCategory F).map k)).symm (fun i ↦ i.down.elim0)
      fun i ↦ i.down.elim0
  exact ExhibitsProduct.empty_iff.1 this

/-- A weak Cartesian structure inverts the maps that forget an additional unit. -/
theorem IsWeakCartesianStructure.isIso_map_app (hF : IsWeakCartesianStructure p F)
    {R : X.HomotopyCategory ⥤ X.HomotopyCategory} {κ : R ⟶ 𝟭 _}
    (h : AdjoinsUnit (homotopyCategoryToBase p) R κ) (s : X.HomotopyCategory) :
    IsIso ((mapHomotopyCategory F).map (κ.app s)) := by
  obtain ⟨hp, hop⟩ := hF.2.1
  have hF₁ := (isOperadMonoid_iff_homotopyCategory hp).1 hF.1
  have hκ := h.isStronglyCocartesian_app s
  obtain ⟨u, k, hk, hu⟩ := h.exists_isUnitObject s
  obtain ⟨z, a, ha⟩ := (hop.isSymmetricMonoidalFibration hp).exists_components
    (rfl : (homotopyCategoryToBase p).obj s = _)
  obtain ⟨c, hc, hl, hc'⟩ :=
    IsSymmetricMonoidalFibration.exists_components_of_adjoinLastToId hκ hk ha
  have h₁ := hF₁ (adjoinLast.obj _) _ (fun i ↦ (c i.down).1) (fun i ↦ (c i.down).2)
    (IsHomLift.domain_eq (homotopyCategoryToBase p) (adjoinLastToId.app _) (κ.app s))
    fun i ↦ hc i.down
  have h₂ := hF₁ _ _ z a rfl ha
  have h₃ : ExhibitsProduct fun i ↦ (mapHomotopyCategory F).map (κ.app s ≫ a i) := by
    refine (congrArg (fun c : ULift.{u} (Fin ((homotopyCategoryToBase p).obj s).arity) →
      Σ t, (R.obj s ⟶ t) ↦ ExhibitsProduct fun i ↦ (mapHomotopyCategory F).map (c i).2)
      (funext fun i ↦ hc' i.down)).mp ?_
    refine (ExhibitsProduct.comp_iff_of_isFinal (ε := fun i : ULift.{u} (Fin _) ↦
      ULift.up.{u} i.down.castSucc) (fun i j hij ↦ ?_) ?_).2 h₁
    · exact ULift.down_injective (Fin.castSucc_injective _ (congrArg ULift.down hij))
    · rintro ⟨i⟩ hi
      induction i using Fin.lastCases with
      | last =>
        rw [hl]
        exact hF.isFinal_of_isUnitObject hu
      | cast i => exact (hi ⟨⟨i⟩, rfl⟩).elim
  refine h₃.isIso_of_comp h₂ _ (fun _ ↦ 𝟙 _) fun i ↦ ?_
  rw [Category.comp_id, ← Functor.map_comp]

/-- A weak Cartesian structure inverts the components of the transformation that forgets an
additional unit. -/
theorem IsWeakCartesianStructure.isIso_map_homEdge_adjoinUnit (hF : IsWeakCartesianStructure p F)
    (h : HasFinalUnit p) (hT : IsTotalTensorProduct p T K L) (x : X _⦋0⦌) :
    IsIso ((mapHomotopyCategory F).map (homMk (homEdge K x))) :=
  (congrArg (fun k ↦ IsIso ((mapHomotopyCategory F).map k)) (toIdOfHomotopy_app K x)).mp
    (hF.isIso_map_app
      (h.adjoinsUnit hF.2.1.1 hF.2.1.2 hT.adjoinUnit_comp hT.isCartesianEdge) (.mk x))

/-- A weak Cartesian structure inverts the components of the transformation to the total tensor
product. -/
theorem IsWeakCartesianStructure.isIso_map_homEdge_tensorProduct
    (hF : IsWeakCartesianStructure p F) (hT : IsTotalTensorProduct p T K L) (x : X _⦋0⦌) :
    IsIso ((mapHomotopyCategory F).map (homMk (homEdge L x))) :=
  ((isWeakCartesianStructure_iff_homotopyCategory hF.2.1.1 hF.2.1.2).1 hF).2
    (N := adjoinLast.obj _) _ (hT.isStronglyCocartesian_homMk x)

/-- A weak Cartesian structure `F` is determined by its restriction to the fiber: it is isomorphic
to the composite of the total tensor product and this restriction. -/
theorem IsWeakCartesianStructure.nonempty_iso (hF : IsWeakCartesianStructure p F)
    (h : HasFinalUnit p) (hT : IsTotalTensorProduct p T K L) :
    Nonempty (mapHomotopyCategory F ≅ mapHomotopyCategory T ⋙
      mapHomotopyCategory (nerveFiberι p _) ⋙ mapHomotopyCategory F) := by
  let κ := toIdOfHomotopy K
  let μ : mapHomotopyCategory R ⟶ mapHomotopyCategory (T ≫ nerveFiberι p _) :=
    homotopyNatTrans (HigherToposTheory.natTransHom L)
  have h₁ : IsIso (Functor.whiskerRight κ (mapHomotopyCategory F)) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun s ↦ ?_
    exact hF.isIso_map_app
      (h.adjoinsUnit hF.2.1.1 hF.2.1.2 hT.adjoinUnit_comp hT.isCartesianEdge) s
  have h₂ : IsIso (Functor.whiskerRight μ (mapHomotopyCategory F)) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun s ↦ ?_
    induction s using HomotopyCategory.rec with | mk y => ?_
    refine (congrArg (fun k ↦ IsIso ((mapHomotopyCategory F).map k)) ?_).mp
      (hF.isIso_map_homEdge_tensorProduct hT y)
    exact (natTransComponent_natTransHom L y).symm
  exact ⟨(asIso (Functor.whiskerRight κ (mapHomotopyCategory F))).symm ≪≫
    asIso (Functor.whiskerRight μ (mapHomotopyCategory F)) ≪≫
    Functor.isoWhiskerRight (eqToIso (mapHomotopyCategory_comp_eq_comp T _)) _⟩

/-- The restriction of a weak Cartesian structure to the fiber preserves finite products. -/
theorem IsWeakCartesianStructure.preservesFiniteProductDiagrams
    (hF : IsWeakCartesianStructure p F) (h : IsCartesianMonoidal p) :
    PreservesFiniteProductDiagrams (nerveFiberι p (.obj 1) ≫ F) := by
  obtain ⟨hp, hop⟩ := hF.2.1
  obtain ⟨T, R, K, L, hT⟩ := (h.hasFinalUnit hp hop).exists_totalTensorProduct hp hop
  have hT' := (isOperadMonoid_iff_homotopyCategory hp).1
    (hT.isWeakCartesianStructure h hp hop).1
  have hF' := (isOperadMonoid_iff_homotopyCategory hp).1 hF.1
  obtain ⟨θ⟩ := hT.nonempty_iso
  rw [mapHomotopyCategory_comp_eq_comp] at θ
  obtain ⟨Φ⟩ := hF.nonempty_iso (h.hasFinalUnit hp hop) hT
  refine preservesFiniteProductDiagrams_of_exists fun J _ Z ↦ ?_
  -- Take an object of `X` with the components `Z j`.
  let N : FinitePointed.{u} := .obj (Nat.card J)
  let ε : ULift.{u} (Fin (Nat.card J)) ≃ J := Equiv.ulift.trans (Finite.equivFin J).symm
  obtain ⟨y, e, hy, he⟩ : ∃ (y : X.HomotopyCategory)
      (e : ∀ j, y ⟶ (mapHomotopyCategory (nerveFiberι p _)).obj (Z j)),
      (homotopyCategoryToBase p).obj y = N ∧
      ∀ i, (homotopyCategoryToBase p).IsStronglyCocartesian (ρ N i) (e (ε i)) := by
    obtain ⟨y, e, hy, he⟩ := hop.2.2 N
      (fun i ↦ (nerveFiberι p (.obj 1)).app (op ⦋0⦌) (HomotopyCategory.objEquiv (Z (ε i))))
      fun i ↦ nerveFiber_over _
    have h (j : J) (i : ULift.{u} (Fin N.arity)) (hij : ε i = j) :
        ∃ a : HomotopyCategory.mk y ⟶ (mapHomotopyCategory (nerveFiberι p _)).obj (Z j),
          (homotopyCategoryToBase p).IsStronglyCocartesian (ρ N i) a := by
      subst hij
      exact ⟨homMk (e i), (he i).isStronglyCocartesian_homMk⟩
    choose a ha using fun j ↦ h j (ε.symm j) (ε.apply_symm_apply j)
    refine ⟨.mk y, a, homotopyCategoryToBase_obj_eq_iff.2 hy, fun i ↦ ?_⟩
    have := ha (ε i)
    rwa [ε.symm_apply_apply] at this
  refine ⟨(mapHomotopyCategory T).obj y,
    fun j ↦ (mapHomotopyCategory T).map (e j) ≫ θ.hom.app (Z j), ?_, ?_⟩
  · refine (ExhibitsProduct.equiv_comp_iff ε).1 ?_
    exact (hT' N y _ _ hy he).of_iso (Iso.refl _) (fun i ↦ θ.app (Z (ε i))) fun i ↦ by simp
  · refine (ExhibitsProduct.equiv_comp_iff ε).1 ?_
    rw [mapHomotopyCategory_comp_eq_comp]
    refine (hF' N y _ _ hy he).of_iso (Φ.symm.app y) (fun i ↦ Φ.app _ ≪≫
      (mapHomotopyCategory (nerveFiberι p _) ⋙ mapHomotopyCategory F).mapIso
        (θ.app (Z (ε i)))) fun i ↦ ?_
    have := Φ.hom.naturality (e (ε i))
    simp only [Functor.comp_map, Functor.map_comp, Iso.trans_hom, Iso.symm_hom,
      Iso.app_hom, Functor.mapIso_hom, Functor.comp_obj] at this ⊢
    rw [← Category.assoc (((mapHomotopyCategory F).map _)), this]
    simp

/-- The composite of a weak Cartesian structure and a functor that preserves finite products is a
weak Cartesian structure. -/
theorem IsWeakCartesianStructure.comp {E : SSet.{u}} [E.Quasicategory]
    (hF : IsWeakCartesianStructure p F) {G : D ⟶ E} (hG : PreservesFiniteProductDiagrams G) :
    IsWeakCartesianStructure p (F ≫ G) := by
  obtain ⟨hp, hop⟩ := hF.2.1
  obtain ⟨hF₁, hF₂⟩ := (isWeakCartesianStructure_iff_homotopyCategory hp hop).1 hF
  refine (isWeakCartesianStructure_iff_homotopyCategory hp hop).2
    ⟨(isOperadMonoid_iff_homotopyCategory hp).2 fun N s z e hs he ↦ ?_,
      fun N s t k hk ↦ ?_⟩
  · have := ((isOperadMonoid_iff_homotopyCategory hp).1 hF₁ N s z e hs he).map hG
    rw [mapHomotopyCategory_comp_eq_comp]
    exact this
  · have := hF₂ k hk
    rw [mapHomotopyCategory_comp_eq_comp]
    exact inferInstanceAs (IsIso ((mapHomotopyCategory G).map ((mapHomotopyCategory F).map k)))

/-- **Weak Cartesian structures and functors that preserve finite products.** Let `p` be a Cartesian
symmetric monoidal ∞-category with fiber `C` over `⟨1⟩`. Restriction to `C` is an equivalence from
the ∞-category of weak Cartesian structures with values in `D` to the ∞-category of functors from
`C` to `D` that preserve finite products. -/
theorem categoricalEquivalences_restrictFunctors_nerveFiberι (h : IsCartesianMonoidal p)
    (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p) (D : SSet.{u}) [D.Quasicategory] :
    SSet.categoricalEquivalences (restrictFunctors (E := D) (P := IsWeakCartesianStructure p)
      (Q := PreservesFiniteProductDiagrams) (nerveFiberι p (.obj 1))
      fun _ hF ↦ hF.preservesFiniteProductDiagrams h) := by
  have hu := h.hasFinalUnit hp hop
  obtain ⟨T, R, K, L, hT⟩ := hu.exists_totalTensorProduct hp hop
  have hD (Y : SSet.{u}) : ((ihom Y).obj D).Quasicategory :=
    HigherToposTheory.functorSimplicialSet_quasicategory Y D
  have hq (Y : SSet.{u}) (P : (Y ⟶ D) → Prop) :
      (functorSubcategory Y D P : SSet.{u}).Quasicategory :=
    HigherToposTheory.fullSubcategory_quasicategory _
  refine (SSet.categoricalEquivalences_iff_exists_inverse _).2
    ⟨restrictFunctors T fun G hG ↦ (hT.isWeakCartesianStructure h hp hop).comp hG, ?_, ?_⟩
  · refine (HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (HigherToposTheory.SliceClassification.areHomotopic_of_comp_fullSubcategory_ι
        (A := functorSubcategory X D (IsWeakCartesianStructure p)) ⟨_, rfl⟩ ?_)
    rw [Category.assoc, restrictFunctors_ι, restrictFunctors_ι_assoc, Category.id_comp,
      ← NatTrans.comp_app, ← pre_map]
    have hw (F) := HigherAlgebra.Quasicategory.property_of_hom
      (𝟙 (functorSubcategory X D (IsWeakCartesianStructure p) : SSet.{u})) F
    have h₁ := areHomotopic_comp_pre_of_isIso K
      (functorSubcategory X D (IsWeakCartesianStructure p)).ι fun F x ↦
        (hw F).isIso_map_homEdge_adjoinUnit hu hT x
    have h₂ := areHomotopic_comp_pre_of_isIso L
      (functorSubcategory X D (IsWeakCartesianStructure p)).ι fun F x ↦
        (hw F).isIso_map_homEdge_tensorProduct hT x
    rw [pre_id, NatTrans.id_app] at h₁
    exact h₂.symm.trans h₁
  · refine (HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (HigherToposTheory.SliceClassification.areHomotopic_of_comp_fullSubcategory_ι
        (A := functorSubcategory _ D PreservesFiniteProductDiagrams) ⟨_, rfl⟩ ?_)
    rw [Category.assoc, restrictFunctors_ι, restrictFunctors_ι_assoc, Category.id_comp,
      ← NatTrans.comp_app, ← pre_map]
    have := HigherToposTheory.areHomotopic_comp_pre hT.areHomotopic
      (functorSubcategory (nerveFiber p (.obj 1)) D PreservesFiniteProductDiagrams).ι
    rw [pre_id, NatTrans.id_app] at this
    exact this

end HigherAlgebra.Operad
