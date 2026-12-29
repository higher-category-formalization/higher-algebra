module

public import HigherAlgebra.Operad.AlgebraCategory
public import HigherAlgebra.Operad.InfinityOperad
public import HigherToposTheory.Chapter1.FibrantSimplicialCategories
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter2.CovariantSimplicialModel
public import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty

-- To compare vertices in the two models of the slice we use the defining equations
-- of the two unexposed equivalences at Δ[0].
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import all HigherToposTheory.Chapter1.MappingSpaces
import all HigherToposTheory.Chapter2.CoherentUnstraighteningEnrichment

/-!
# The simplicial category of ∞-operads

For each pair of ∞-operads, take the core of their algebra category. A map from a Kan
complex into a slice Hom lands in this core if its vertices preserve inert edges.
Apply this to the unit and to the product of two mapping spaces. The inclusions into
the slice then detect all three enriched category laws.

See Higher Algebra, Definition 2.1.4.1 (September 18, 2017, p. 188).
-/

@[expose] public section

open CategoryTheory HigherAlgebra HigherToposTheory
open LeanFormalizations.Quasicategories MonoidalCategory Opposite SSet
open scoped Simplicial SimplicialUnstraightening

universe u

noncomputable section

open scoped MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)

namespace HigherAlgebra.Operad

/-- A small ∞-operad over the nerve of finite pointed sets. -/
abbrev SmallOperad := {P : Σ X : SSet.{u}, X ⟶ FinitePointed.nerve.{u} //
  ∃ _ : P.1.Quasicategory, IsInfinityOperad P.2}

namespace SmallOperad

instance (P : SmallOperad) : P.val.1.Quasicategory := P.2.choose

/-- The underlying simplicial set over the base. -/
abbrev toOver (P : SmallOperad.{u}) := Over.mk P.1.2

/-- The full subcategory of the slice functor category on operad maps. -/
abbrev algebras (P Q : SmallOperad.{u}) := algebraSubcomplex P.1.2 Q.1.2

/-- The space of operad maps, retaining only equivalences between them. -/
abbrev mappingSpace (P Q : SmallOperad.{u}) :=
  (equivalenceCore (algebras P Q : SSet.{u}) : SSet.{u})

/-- The simplicial set of all families of maps over the base. -/
abbrev ambientHom (P Q : SmallOperad.{u}) := sliceEnrichedMapping (toOver P) (toOver Q)

/-- The comparison between maps over the base and the slice enrichment. -/
abbrev sectionIso (P Q : SmallOperad.{u}) := sliceSimplicialSectionIso (toOver P) (toOver Q)

/-- Include the core of the algebra category in the enriched mapping object of the slice. -/
abbrev inclusion (P Q : SmallOperad.{u}) : mappingSpace P Q ⟶ ambientHom P Q :=
  (equivalenceCore (algebras P Q : SSet.{u})).ι ≫ (algebras P Q).ι ≫ (sectionIso P Q).hom

attribute [local instance] sliceSimplicialEnrichment

instance kanComplex_mappingSpace (P Q : SmallOperad.{u}) : (mappingSpace P Q).KanComplex :=
  kanComplex_equivalenceCore _

instance mono_inclusion (P Q : SmallOperad.{u}) : Mono (inclusion P Q) := by
  unfold inclusion
  infer_instance

/-- Every vertex of the mapping space preserves inert edges. -/
theorem isOperadMap_vertex (P Q : SmallOperad.{u}) (f : (mappingSpace P Q) _⦋0⦌) :
    IsOperadMap P.1.2 Q.1.2
      ((sliceZeroHomEquiv _ _).symm ((inclusion P Q).app (op ⦋0⦌) f)).left := by
  exact (mem_algebraSubcomplex_zero (p := P.1.2) (q := Q.1.2) (A := f.1.1)).mp f.1.2

/-- A Kan family over the base factors through the mapping space as soon as all its vertices
are maps of ∞-operads. -/
def liftMappingSpace (P Q : SmallOperad.{u}) {K : SSet.{u}} [K.KanComplex] (f : K ⟶ ambientHom P Q)
    (hf : ∀ x : K _⦋0⦌, IsOperadMap P.1.2 Q.1.2
        ((sliceZeroHomEquiv _ _).symm (f.app (op ⦋0⦌) x)).left) : K ⟶ mappingSpace P Q :=
  (equivalenceCoreLiftEquiv _ _).symm
    (Subcomplex.lift (f ≫ (sectionIso P Q).inv) (B := algebras P Q) (by
      apply range_le_fullSubcategory_of_vertices (operadMapProperty _ _)
      intro x
      let g := (f ≫ (sectionIso P Q).inv).app (op ⦋0⦌) x
      change IsOperadMap _ _ (overMappingSpaceVertexEquiv (toOver P) (toOver Q) g).left
      have h : (sectionIso P Q).hom.app (op ⦋0⦌) g = f.app (op ⦋0⦌) x := by
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (by
          show (f ≫ (sectionIso P Q).inv) ≫ (sectionIso P Q).hom = f
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]) (op ⦋0⦌)) x
      specialize hf x
      rw [← h] at hf
      exact hf))

/-- The lift recovers the original family after inclusion. Monicity gives uniqueness. -/
theorem lift_inclusion (P Q : SmallOperad.{u}) {K : SSet.{u}} [K.KanComplex]
    (f : K ⟶ ambientHom P Q) (hf) :
    liftMappingSpace P Q f hf ≫ inclusion P Q = f := by
  unfold inclusion liftMappingSpace
  erw [← Category.assoc, show _ ≫ (equivalenceCore (algebras P Q : SSet.{u})).ι = _ from
    (equivalenceCoreLiftEquiv _ _).apply_symm_apply _, ← Category.assoc,
    Subcomplex.lift_ι (B := algebras P Q),
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The parameter space of the enriched identity is Kan. -/
theorem kanComplex_unit : (𝟙_ SSet.{u}).KanComplex := by
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  exact ⟨CartesianMonoidalCategory.toUnit _, Subsingleton.elim _ _⟩

/-- The parameter space of two composable families is Kan. -/
theorem kanComplex_tensor {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] :
    (X ⊗ Y).KanComplex := by
  refine (kanComplex_iff_hornFilling _).2 fun n i f ↦ ?_
  obtain ⟨a, ha⟩ := (kanComplex_iff_hornFilling X).1 inferInstance n i (f ≫ fst _ _)
  obtain ⟨b, hb⟩ := (kanComplex_iff_hornFilling Y).1 inferInstance n i (f ≫ snd _ _)
  refine ⟨lift a b, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ha]
  · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, hb]

attribute [local instance] kanComplex_unit kanComplex_tensor

/-- The identity operad map. -/
def identity (P : SmallOperad.{u}) : 𝟙_ SSet.{u} ⟶ mappingSpace P P :=
  liftMappingSpace P P (eId _ (toOver P)) fun _ ↦ by
    change IsOperadMap _ _
      ((sliceZeroHomEquiv _ _).symm (sliceZeroHomEquiv _ _ (𝟙 (toOver P)))).left
    rw [Equiv.symm_apply_apply]
    exact IsOperadMap.id _

/-- Composition with a common simplicial parameter. -/
def composition (P Q R : SmallOperad.{u}) :
    mappingSpace P Q ⊗ mappingSpace Q R ⟶ mappingSpace P R :=
  liftMappingSpace P R
    ((inclusion P Q ⊗ₘ inclusion Q R) ≫ eComp _ (toOver P) (toOver Q) (toOver R)) fun ⟨f, g⟩ ↦ by
    let a := (sliceZeroHomEquiv _ _).symm ((inclusion P Q).app (op ⦋0⦌) f)
    let b := (sliceZeroHomEquiv _ _).symm ((inclusion Q R).app (op ⦋0⦌) g)
    have h : (eComp SSet.{u} (toOver P) (toOver Q) (toOver R)).app (op ⦋0⦌)
        (sliceZeroHomEquiv _ _ a, sliceZeroHomEquiv _ _ b) = sliceZeroHomEquiv _ _ (a ≫ b) := by
      apply Subtype.ext
      change lift (fst _ _ ≫ a.left) (snd _ _) ≫ fst _ _ ≫ b.left = fst _ _ ≫ a.left ≫ b.left
      rw [CartesianMonoidalCategory.lift_fst_assoc, Category.assoc]
    unfold a b at h
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    change IsOperadMap _ _ ((sliceZeroHomEquiv _ _).symm ((eComp SSet.{u} (toOver P) (toOver Q)
      (toOver R)).app (op ⦋0⦌)
        ((inclusion P Q).app (op ⦋0⦌) f, (inclusion Q R).app (op ⦋0⦌) g))).left
    rw [h, Equiv.symm_apply_apply]
    exact (isOperadMap_vertex P Q f).comp (isOperadMap_vertex Q R g)

/-- The identity restricts the identity of the slice. -/
theorem identity_inclusion (P : SmallOperad.{u}) : identity P ≫ inclusion P P = eId _ (toOver P) :=
  lift_inclusion _ _ _ _

/-- Composition restricts slice composition in every simplicial degree. -/
theorem composition_inclusion (P Q R : SmallOperad.{u}) :
    composition P Q R ≫ inclusion P R =
      (inclusion P Q ⊗ₘ inclusion Q R) ≫ eComp _ (toOver P) (toOver Q) (toOver R) :=
  lift_inclusion _ _ _ _

/-- The simplicial category of small ∞-operads of Higher Algebra, Definition 2.1.4.1. -/
@[instance_reducible] def enrichment : EnrichedCategory SSet.{u} SmallOperad.{u} where
  Hom := mappingSpace
  id := identity
  comp := composition
  id_comp P Q := by
    apply (cancel_mono (inclusion P Q)).mp
    rw [Category.assoc, Category.assoc, composition_inclusion, ← Category.assoc (identity _ ▷ _),
      ← tensorHom_id, tensorHom_comp_tensorHom, identity_inclusion, Category.id_comp,
      tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]
    exact (congrArg (inclusion P Q ≫ ·) (e_id_comp SSet.{u} (toOver P) (toOver Q))).trans
      (Category.comp_id _)
  comp_id P Q := by
    apply (cancel_mono (inclusion P Q)).mp
    rw [Category.assoc, Category.assoc, composition_inclusion, ← Category.assoc (_ ◁ identity _),
      ← id_tensorHom, tensorHom_comp_tensorHom, identity_inclusion, Category.id_comp,
      tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc]
    exact (congrArg (inclusion P Q ≫ ·) (e_comp_id SSet.{u} (toOver P) (toOver Q))).trans
      (Category.comp_id _)
  assoc W X Y Z := by
    apply (cancel_mono (inclusion W Z)).mp
    rw [Category.assoc, Category.assoc, Category.assoc, composition_inclusion,
      composition_inclusion,
      whiskerRight_comp_tensorHom_assoc, composition_inclusion,
      whiskerLeft_comp_tensorHom_assoc, composition_inclusion,
      ← tensorHom_comp_whiskerRight_assoc (inclusion W X ⊗ₘ inclusion X Y)
        (eComp _ (toOver W) (toOver X) (toOver Y)) (inclusion Y Z),
      ← tensorHom_comp_whiskerLeft_assoc (inclusion W X) (inclusion X Y ⊗ₘ inclusion Y Z)
        (eComp _ (toOver X) (toOver Y) (toOver Z)),
      ← associator_inv_naturality_assoc]
    exact congrArg ((inclusion W X ⊗ₘ inclusion X Y ⊗ₘ inclusion Y Z) ≫ ·)
      (e_assoc SSet.{u} (toOver W) (toOver X) (toOver Y) (toOver Z))

attribute [local instance] enrichment

/-- The coherent nerve of the simplicial category of small ∞-operads.
The universe lift puts the enriched Hom objects in the universe of objects. -/
abbrev nerve : SSet.{u + 1} :=
  simplicialNerveFunctor.obj (simplicialEnrichmentULift.{u, u + 1} SmallOperad.{u})

/-- The mapping spaces are Kan, so HTT Proposition 1.1.5.10 applies to the lifted enrichment. -/
theorem quasicategory_nerve : nerve.{u}.Quasicategory := by
  apply simplicialNerve_quasicategory_of_isFibrant
  intro P Q
  exact (kanComplex_ulift_iff.{u, u + 1} _).mpr (kanComplex_mappingSpace P Q)

end SmallOperad
end HigherAlgebra.Operad
