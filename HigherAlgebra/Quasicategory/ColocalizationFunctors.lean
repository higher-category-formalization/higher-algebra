module

public import HigherAlgebra.Quasicategory.ColocalizingEdge
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import HigherToposTheory.Chapter6.FiniteLimitColimitRelations
import HigherAlgebra.Quasicategory.ColocalizingSquare
import HigherAlgebra.Quasicategory.ColocalizingTransformation
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.FunctorSubcategories
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.LocalicLeftRestrictionInputs
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter6.StronglySaturatedReflections

/-!
# Functors that invert the counit of a colocalization

Let `P` be a property of the objects of a quasicategory `X` such that every object of `X` is the
target of a `P`-colocalizing edge whose source has the property `P`. We consider the functors from
`X` to a quasicategory `K` that send all these edges to equivalences (`InvertsColocalizing`).
Restriction to the full subcategory of the objects with the property `P` is an equivalence from the
quasicategory of these functors to the quasicategory of all functors on the subcategory
(`isCategoricalEquivalence_restrict_invertsColocalizing`).

The inverse is composition with the coreflection `R`. The colocalizing edges form a transformation
from `R` to the identity, and composition with a functor that inverts these edges makes it an
equivalence of functors.
-/

public section

open CategoryTheory HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (AreHomotopic InvertsMorphisms areHomotopic_curry_iff fullSubcategory
  functorSimplicialSet_quasicategory fullSubcategory_quasicategory)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.FiniteLimitColimit (functorSubcategory)
open HigherToposTheory.LocalEquivalences (functionSpaceVertexEquiv_symm_app)
open HigherToposTheory.PresheafToposCotensors (areHomotopic_of_comp_fullSubcategory_ι)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda areHomotopic_of_homotopy
  homotopyPrecomp homEdge_homotopyPrecomp)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X K : SSet.{u}} [X.Quasicategory]

/-- A functor `F` inverts the colocalizing edges for `P` if it sends every edge whose source has the
property `P` and that is colocalizing for `P` to an equivalence. -/
@[expose] def InvertsColocalizing (P : ObjectProperty X.HomotopyCategory) [K.Quasicategory]
    (F : X ⟶ K) : Prop :=
  InvertsMorphisms (fun d _ e ↦ P (HomotopyCategory.mk d) ∧ IsColocalizing P e) F

variable [K.Quasicategory] {P : ObjectProperty X.HomotopyCategory}

section

variable {T : SSet.{u}}

private noncomputable def cylinder {l : X ⟶ X} (ε : SSet.Homotopy l (𝟙 X))
    (g : T ⟶ (ihom X).obj K) :
    SSet.Homotopy (l ▷ T ≫ uncurry g) (uncurry g) :=
  homotopyOfCylinder (lift (fst X T ▷ Δ[1] ≫ ε.h) (fst _ _ ≫ snd X T) ≫ uncurry g)
    (by
      rw [← Category.assoc]
      refine congrArg (· ≫ uncurry g) ?_
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
          SSet.ι₀_comp, Category.assoc, ε.h₀, CartesianMonoidalCategory.whiskerRight_fst]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.ι₀_fst_assoc,
          CartesianMonoidalCategory.whiskerRight_snd])
    (by
      rw [← Category.assoc]
      refine (congrArg (· ≫ uncurry g) ?_).trans (Category.id_comp _)
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
          SSet.ι₁_comp, Category.assoc, ε.h₁, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.ι₁_fst_assoc,
          Category.id_comp])

omit [X.Quasicategory] [K.Quasicategory] in
private theorem homEdge_cylinder {l : X ⟶ X} (ε : SSet.Homotopy l (𝟙 X))
    (g : T ⟶ (ihom X).obj K)
    (z : (X ⊗ T : SSet.{u}) _⦋0⦌) :
    (homEdge (cylinder ε g) z).edge =
      ((homEdge ε ((fst X T).app _ z)).map
        ((functionSpaceVertexEquiv X K).symm (g.app (op ⦋0⦌) ((snd X T).app _ z)))).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [homEdge_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda,
    functionSpaceVertexEquiv_symm_app]
  refine Eq.trans (Category.assoc _ _ _).symm
    (Eq.trans (congrArg (· ≫ uncurry g) ?_) (Category.assoc _ _ _))
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
    rw [← Category.assoc]
    refine congrArg (· ≫ ε.h) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.const_comp]
    · simp
  · simp [SSet.const_comp, SSet.comp_const]

end

/-- Suppose that every object of `X` is the target of a colocalizing edge for `P` whose source has
the property `P`. Then restriction to the objects with the property `P` is an equivalence from the
functors that invert the colocalizing edges to all functors on these objects. -/
theorem isCategoricalEquivalence_restrict_invertsColocalizing
    (h : ∀ x : X _⦋0⦌, ∃ (d : X _⦋0⦌) (e : Edge d x), P (HomotopyCategory.mk d) ∧
      IsColocalizing P e) :
    IsCategoricalEquivalence ((functorSubcategory X K (InvertsColocalizing P)).ι ≫
      (pre (fullSubcategory X P).ι).app K) := by
  obtain ⟨R, hR⟩ := exists_isQuasicategoryLeftAdjoint_fullSubcategory_ι h
  obtain ⟨ε, hε⟩ := exists_homotopy_isColocalizing hR
  have hP (x : X _⦋0⦌) : P (HomotopyCategory.mk ((R ≫ (fullSubcategory X P).ι).app (op ⦋0⦌) x)) :=
    prop_fullSubcategory (R.app _ x)
  let ι := (fullSubcategory X P).ι
  let T := functorSubcategory X K (InvertsColocalizing P)
  have : (T : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory X P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : ((ihom X).obj K).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((ihom (fullSubcategory X P : SSet.{u})).obj K).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hι {a b : (fullSubcategory X P : SSet.{u}) _⦋0⦌} (e : Edge a b)
      (he : IsIso (homMk (e.map ι))) : IsIso (homMk e) := by
    obtain ⟨h⟩ := (HigherToposTheory.isFullyFaithful_fullSubcategory_ι P).ordinary
    have : IsIso ((mapHomotopyCategory ι).map (homMk e)) := he
    exact h.isIso_of_isIso_map (homMk e)
  have hRT (G : (fullSubcategory X P : SSet.{u}) ⟶ K) : InvertsColocalizing P (R ≫ G) := by
    intro d x e ⟨hd, he⟩
    have h₁ := hι (e.map R) (he.isIso_homMk_map ε hε)
    exact inferInstanceAs (IsIso ((mapHomotopyCategory G).map (homMk (e.map R))))
  let r : ((ihom (fullSubcategory X P : SSet.{u})).obj K) ⟶ (T : SSet.{u}) :=
    liftFunctors ((pre R).app K) fun G ↦ by
      rw [functionSpaceVertexEquiv_symm_pre]
      exact hRT _
  have hr : r ≫ T.ι = (pre R).app K := liftFunctors_ι _ _
  have h₁ : AreHomotopic (r ≫ T.ι ≫ (pre ι).app K) (𝟙 _) := by
    have hιR : AreHomotopic (ι ≫ R) (𝟙 _) := by
      refine areHomotopic_of_comp_fullSubcategory_ι _ ?_
      refine areHomotopic_of_homotopy (homotopyPrecomp ι ε) fun x ↦ ?_
      rw [homEdge_homotopyPrecomp]
      have hi : IsIso (homMk (Edge.id ((𝟙 X : X ⟶ X).app (op ⦋0⦌) (ι.app (op ⦋0⦌) x)))) := by
        rw [SSet.HomotopyCategory.homMk_id]
        infer_instance
      obtain ⟨n, hn, hn'⟩ := (hε (ι.app (op ⦋0⦌) x)).exists_isIso
        (isColocalizing_of_isIso_homMk (P := P) (Edge.id _)) (hP _) (prop_fullSubcategory x)
      rw [← hn']
      exact IsIso.comp_isIso' hn hi
    rw [← Category.assoc, hr, ← NatTrans.comp_app, ← pre_map]
    have := HigherToposTheory.areHomotopic_comp_pre (D := K) hιR (𝟙 _)
    rwa [Category.id_comp, Category.id_comp, pre_id] at this
  have h₂ : AreHomotopic ((T.ι ≫ (pre ι).app K) ≫ r) (𝟙 _) := by
    refine areHomotopic_of_comp_fullSubcategory_ι _ ?_
    change AreHomotopic (((T.ι ≫ (pre ι).app K) ≫ r) ≫ T.ι) (𝟙 _ ≫ T.ι)
    have e₁ : ((T.ι ≫ (pre ι).app K) ≫ r) ≫ T.ι = curry ((R ≫ ι) ▷ _ ≫ uncurry T.ι) := by
      rw [Category.assoc, hr, Category.assoc, ← NatTrans.comp_app, ← pre_map]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_pre, ← Category.assoc]
      refine (congrArg (· ≫ (ihom.ev X).app K) (whisker_exchange (R ≫ ι) T.ι)).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (uncurry_eq _).symm)
    have e₂ : 𝟙 _ ≫ T.ι = curry (uncurry T.ι) := by rw [curry_uncurry, Category.id_comp]
    rw [e₁, e₂, areHomotopic_curry_iff]
    refine areHomotopic_of_homotopy (cylinder ε T.ι) fun z ↦ ?_
    have hF : InvertsColocalizing P ((functionSpaceVertexEquiv X K).symm
        (T.ι.app (op ⦋0⦌) ((snd X (T : SSet.{u})).app _ z))) := property_of_hom (𝟙 _) _
    have := hF (homEdge ε ((fst X (T : SSet.{u})).app _ z)) ⟨hP _, hε _⟩
    rw [← isEquivalenceEdge_edge_iff] at this ⊢
    rwa [homEdge_cylinder]
  exact (HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
    ((categoricalEquivalences_iff_exists_inverse _).2 ⟨r,
      (HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂,
      (HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁⟩)

end HigherAlgebra.Quasicategory
