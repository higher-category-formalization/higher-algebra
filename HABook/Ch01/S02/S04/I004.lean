module

public import HASpec.Ch01.S02.S04.I004
import HigherAlgebra.FilteredObjects.ConnectiveColimit
import HigherAlgebra.FilteredObjects.ExtensionByZeroExistence
import HigherAlgebra.FilteredObjects.FirstPage
import HigherAlgebra.FilteredObjects.GeometricRealization
import HigherAlgebra.FilteredObjects.HomotopyObjectsOfColimits
import HigherAlgebra.GappedObjects.AssociatedSpectralSequence
import HigherAlgebra.GappedObjects.Transformations
import HigherAlgebra.Homology.SpectralSequenceConvergence
import HigherAlgebra.Homology.SpectralSequenceReindexing
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Limits.SequentialColimits
import HigherAlgebra.Stable.FilteredObjectConvergence
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.HeartColimits
import HigherAlgebra.Stable.TruncationColimits
import HigherToposTheory.Chapter5.SiftedPresheafGeneration

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open CategoryTheory.Abelian HigherAlgebra HigherAlgebra.FilteredObjects HigherAlgebra.GappedObjects
open HigherAlgebra.Homology HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed
open HigherAlgebra.Quasicategories HigherAlgebra.Stable
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe v w

namespace HABook

/-- Transport of a compatibility with differentials along isomorphisms. -/
private theorem comp_eq_comp_iff {A : Type*} [Category* A] {P P' Q Q' K K' L M N : A} {φ : K ⟶ P}
    {φ' : K' ⟶ P'} (hφ' : IsIso φ') {v : Q' ≅ P'} {w : Q ≅ P} {D : Q' ⟶ Q} {m : K' ⟶ L} {k : L ⟶ K}
    (h : φ' ≫ v.inv ≫ D ≫ w.hom = (m ≫ k) ≫ φ) {t : P ⟶ M} {t' : P' ⟶ N} {d : N ⟶ M} :
    D ≫ w.hom ≫ t = v.hom ≫ t' ≫ d ↔ m ≫ k ≫ φ ≫ t = (φ' ≫ t') ≫ d := by
  have h₁ : m ≫ k ≫ φ ≫ t = φ' ≫ v.inv ≫ D ≫ w.hom ≫ t := by
    simpa only [Category.assoc] using congrArg (· ≫ t) h.symm
  rw [h₁, Category.assoc, cancel_epi, Iso.inv_comp_eq]

/-- Composition with the inverse of an isomorphism `v ≪≫ a`, if `a` is compatible with maps from
`K`. -/
private theorem comp_trans_inv {A : Type*} [Category* A] {K P P' Q B : A} {t : K ⟶ P} {t' : K ⟶ P'}
    {a : P' ≅ P} {v : Q ≅ P'} (h : t' ≫ a.hom = t) (x : Q ⟶ B) :
    t ≫ (v ≪≫ a).inv ≫ x = t' ≫ v.inv ≫ x := by
  simp [← h]

/-- Sequential colimits in the heart exist and are exact. -/
private theorem exists_hasExactColimitsOfShape_nat {C : SSet.{max w v}} [C.Quasicategory]
    {P Q : ObjectProperty C.HomotopyCategory} (hC : IsStable C) (h : IsTStructure P Q)
    {A : Type w} [Category.{v} A] [Abelian A] (hK : HasColimitsOfShape sequenceShape C)
    (hQ : StableUnderColimitsOfShape Q sequenceShape)
    {e : (fullSubcategory C (P ⊓ Q) : SSet.{max w v}) ⟶ nerve A}
    (he : SSet.categoricalEquivalences e) :
    ∃ _ : CategoryTheory.Limits.HasColimitsOfShape ℕ A, HasExactColimitsOfShape ℕ A := by
  obtain ⟨j, h₁, h₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse e).1 he
  have hj : SSet.categoricalEquivalences j :=
    (SSet.categoricalEquivalences_iff_exists_inverse j).2 ⟨e, h₂, h₁⟩
  have := (hasColimitsOfShape_sequenceShape_nerve_iff A).1
    (.of_categoricalEquivalences hj (h.hasColimitsOfShape_heart hC hK))
  exact ⟨this, h.hasExactColimitsOfShape_nat hC hK hQ hj⟩

/-- The restriction of a family of boundary maps along an order-preserving map. -/
private theorem IsBoundary.restrict {C : SSet.{w}} [C.Quasicategory] {I J : Type w} [PartialOrder I]
    [PartialOrder J] {Y : nerve (OrderedPairs I) ⟶ C}
    {s : C ⟶ (ihom ((Δ[1] : SSet.{w}) ⊗ Δ[1])).obj C}
    {d : ∀ a b : OrderedPairs I, a.1.2 = b.1.1 → (mk (Y.app _ (nerveEquiv.symm b)) ⟶
      (SSet.mapHomotopyCategory (suspension s)).obj (mk (Y.app _ (nerveEquiv.symm a))))}
    (hd : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k),
      IsBoundary s Y hij hjk (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl)) (f : J →o I) :
    ∃ d' : ∀ a b : OrderedPairs J, a.1.2 = b.1.1 →
        (mk ((OrderedPairs.map f ≫ Y).app _ (nerveEquiv.symm b)) ⟶
          (SSet.mapHomotopyCategory (suspension s)).obj
            (mk ((OrderedPairs.map f ≫ Y).app _ (nerveEquiv.symm a)))),
      (∀ {i j k : J} (hij : i ≤ j) (hjk : j ≤ k), IsBoundary s (OrderedPairs.map f ≫ Y) hij hjk
        (d' ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl)) ∧
      ∀ a b h, d' a b h = d ⟨(f a.1.1, f a.1.2), f.monotone a.2⟩
        ⟨(f b.1.1, f b.1.2), f.monotone b.2⟩ (congrArg f h) :=
  ⟨_, fun hij hjk ↦ (isBoundary_map_iff f hij hjk).2 (hd _ _), fun _ _ _ ↦ rfl⟩

/-- The differentials of the first page are the boundary maps, up to desuspension. -/
private theorem factorThruImage_comp_d {C : SSet.{w}} [C.Quasicategory]
    {Y : nerve (OrderedPairs (ULift.{w} ℤ)) ⟶ C} (hY : IsGapped Y)
    {s : C ⟶ (ihom ((Δ[1] : SSet.{w}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    [HasShift C.HomotopyCategory ℤ] [Preadditive C.HomotopyCategory]
    [HasZeroObject C.HomotopyCategory]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
    [Pretriangulated C.HomotopyCategory]
    {ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      SSet.mapHomotopyCategory (suspension s)} (H : IsSuspensionTriangulation s ι)
    {d : ∀ a b : OrderedPairs (ULift.{w} ℤ), a.1.2 = b.1.1 → (mk (Y.app _ (nerveEquiv.symm b)) ⟶
      (SSet.mapHomotopyCategory (suspension s)).obj (mk (Y.app _ (nerveEquiv.symm a))))}
    (hd : ∀ {i j k : ULift.{w} ℤ} (hij : i ≤ j) (hjk : j ≤ k),
      IsBoundary s Y hij hjk (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl))
    {A : Type*} [Category* A] [Abelian A] (G : C.HomotopyCategory ⥤ A) [G.IsHomological] (q : ℤ)
    {S : SpectralSequence A SpectralObject.homologicalShape 1} {u}
    (hS : ((hY.spectralObject hs H d hd).homology G).IsAssociated ⟨ULift.up, fun _ _ h ↦ h⟩ S u)
    (p : ℕ) :
    factorThruImage (((hY.spectralObject hs H d hd).homology G).transition ⟨ULift.up, fun _ _ h ↦ h⟩
        1 le_rfl (p + 1 : ℕ) q) ≫ (u 1 le_rfl (p + 1 : ℕ) q).inv ≫
          (S.page 1 le_rfl).d (((p + 1 : ℕ) : ℤ), q) ((p : ℤ), q) ≫ (u 1 le_rfl p q).hom =
      ((CategoryTheory.shiftFunctor C.HomotopyCategory (-((p + 1 : ℕ) + q)) ⋙ G).map
        (d (.int (p - 1) p (by omega)) (.int ((p + 1 : ℕ) - 1) (p + 1 : ℕ) (by omega))
          (congrArg ULift.up (by omega))) ≫ (desuspension ι G (by omega)).hom.app _) ≫
        factorThruImage (((hY.spectralObject hs H d hd).homology G).transition
          ⟨ULift.up, fun _ _ h ↦ h⟩ 1 le_rfl p q) := by
  have h₀ : (p : ℤ) = ((p + 1 : ℕ) : ℤ) - 1 := by omega
  refine ((hY.isImageDifferential_iff hs H hd G _ le_rfl h₀ (by omega)).1
    (hS.1 1 le_rfl _ q p q h₀ (by omega))).1.trans ?_
  have e {X Y Z : C.HomotopyCategory} {B : A} (n : ℤ) (x : X ⟶ Y) (y : Y ⟶ Z)
      (z : G.obj (Z⟦n⟧) ⟶ B) : G.map ((x ≫ y)⟦n⟧') ≫ z = G.map (x⟦n⟧') ≫ G.map (y⟦n⟧') ≫ z := by
    simp only [Functor.map_comp, Category.assoc]
  exact (congrArg (· ≫ _) (e _ _ _ _))

/-- Families of isomorphisms correspond to each other under the composition with a fixed family. -/
private theorem existsUnique_of_iso {A I₁ I₂ I₃ : Type*} [Category* A] {D : I₁ → I₂ → I₃ → Prop}
    {K L : I₃ → ℕ → A} {M : I₁ → ℕ → A} (e : ∀ i j k, D i j k → ∀ p, K k p ≅ L k p)
    {P : (∀ i j k, D i j k → ∀ p, L k p ≅ M i p) → Prop}
    {Q : (∀ i j k, D i j k → ∀ p, K k p ≅ M i p) → Prop} (hQ : ∃! Θ, Q Θ)
    (hP : ∀ Θ Θ', (∀ i j k h p, (Θ' i j k h p).hom = (e i j k h p).hom ≫ (Θ i j k h p).hom) →
      (P Θ ↔ Q Θ')) : ∃! Θ, P Θ := by
  obtain ⟨Θ₀, h₀, hu⟩ := hQ
  refine ⟨fun i j k h p ↦ (e i j k h p).symm ≪≫ Θ₀ i j k h p, (hP _ _ fun _ _ _ _ _ ↦ ?_).2 h₀,
    fun Θ hΘ ↦ ?_⟩
  · exact (Iso.hom_inv_id_assoc _ _).symm
  · have h₁ := hu (fun i j k h p ↦ e i j k h p ≪≫ Θ i j k h p)
      ((hP Θ _ fun _ _ _ _ _ ↦ rfl).1 hΘ)
    subst h₁
    funext i j k h p
    exact (Iso.symm_self_id_assoc _ _).symm

/-- The statement on the first page for the images `E` of the transition maps. The maps `φ` compare
the objects of the pairs `(p - 1, p)` with these images, and `R` is the relation between a gapped
object and its spectral sequences. -/
private theorem existsUnique_identification {C : SSet.{w}} [C.Quasicategory]
    {s : C ⟶ (ihom ((Δ[1] : SSet.{w}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    [HasShift C.HomotopyCategory ℤ] [Preadditive C.HomotopyCategory]
    [HasZeroObject C.HomotopyCategory]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
    [Pretriangulated C.HomotopyCategory]
    {ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      SSet.mapHomotopyCategory (suspension s)}
    {A : Type*} [Category* A] [Abelian A] (G : C.HomotopyCategory ⥤ A) (q : ℤ)
    (hG : ∃! Θ, IsFirstPageIso ι G q Θ)
    (E : ∀ (_ : nerve (OrderedPairs (WithBot (ULift.{w} ℤ))) ⟶ C) (r : ℤ), 1 ≤ r → ℤ → ℤ → A)
    (φ : ∀ Y (p : ℕ), (CategoryTheory.shiftFunctor C.HomotopyCategory (-(p + q)) ⋙ G).obj
      (mk (Y.app _ (nerveEquiv.symm (layerPair p)))) ⟶ E Y 1 le_rfl p q)
    (hφ : ∀ Y, IsGapped Y → ∀ p, IsIso (φ Y p))
    (R : ∀ Y (S : SpectralSequence A SpectralObject.homologicalShape 1),
      (∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ), (S.page r h).X (p, q) ≅ E Y r h p q) → Prop)
    (hR : ∀ Y, IsGapped Y → ∃ S u, R Y S u)
    (hR' : ∀ Y, IsGapped Y → ∀ {d : ∀ a b : OrderedPairs (WithBot (ULift.{w} ℤ)), a.1.2 = b.1.1 →
      (mk (Y.app _ (nerveEquiv.symm b)) ⟶ (SSet.mapHomotopyCategory (suspension s)).obj
        (mk (Y.app _ (nerveEquiv.symm a))))},
      (∀ {i j k : WithBot (ULift.{w} ℤ)} (hij : i ≤ j) (hjk : j ≤ k),
        IsBoundary s Y hij hjk (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl)) → ∀ S u, R Y S u → ∀ p : ℕ,
      φ Y (p + 1) ≫ (u 1 le_rfl (p + 1 : ℕ) q).inv ≫
          (S.page 1 le_rfl).d (((p + 1 : ℕ) : ℤ), q) ((p : ℤ), q) ≫ (u 1 le_rfl p q).hom =
        ((CategoryTheory.shiftFunctor C.HomotopyCategory (-((p + 1 : ℕ) + q)) ⋙ G).map
          (d (layerPair p) (layerPair (p + 1)) (layerPair_succ p)) ≫
            (desuspension ι G (by omega)).hom.app _) ≫ φ Y p) :
    ∃! Θ : ∀ X F Y, IsFilteredBy X F Y → ∀ p : ℕ, E Y 1 le_rfl p q ≅
        ((AlgebraicTopology.normalizedMooreComplex A).obj (DoldKan.homotopySimplicialObject X ⋙
          CategoryTheory.shiftFunctor C.HomotopyCategory (-q) ⋙ G)).X p,
      (∀ X F Y (h : IsFilteredBy X F Y) (a : mk (X.app _ (nerveEquiv.symm (AsSmall.up.obj
          (op ⦋0⦌)))) ⟶ mk (Y.app _ (nerveEquiv.symm (pairFromBot ⟨(0 : ℕ)⟩)))),
        Represents (SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map
          (show nonemptyInclusion.obj ⟨(0, op ⦋0⦌), le_refl 0⟩ ⟶ row.obj 0 from
            ObjectProperty.homMk (𝟙 0, (WithInitial.starInitial.to _).op)))).edge ≫ F) a →
        (CategoryTheory.shiftFunctor C.HomotopyCategory (-((0 : ℕ) + q)) ⋙ G).map (a ≫ valueHom Y
          (show pairFromBot _ ≤ layerPair 0 from ⟨bot_le, le_rfl⟩)) ≫ φ Y 0 ≫ (Θ X F Y h 0).hom ≫
            (AlgebraicTopology.NormalizedMooreComplex.objX (DoldKan.homotopySimplicialObject X ⋙
              CategoryTheory.shiftFunctor C.HomotopyCategory (-q) ⋙ G) 0).arrow =
          (eqToHom (by simp) : CategoryTheory.shiftFunctor C.HomotopyCategory (-((0 : ℕ) + q)) ⋙
            G ⟶ CategoryTheory.shiftFunctor C.HomotopyCategory (-q) ⋙ G).app _) ∧
      (∀ X F Y (h : IsFilteredBy X F Y) S u, R Y S u → ∀ p : ℕ,
        (S.page 1 le_rfl).d (((p + 1 : ℕ) : ℤ), q) ((p : ℤ), q) ≫ (u 1 le_rfl p q).hom ≫
            (Θ X F Y h p).hom =
          (u 1 le_rfl (p + 1 : ℕ) q).hom ≫ (Θ X F Y h (p + 1)).hom ≫
            ((AlgebraicTopology.normalizedMooreComplex A).obj (DoldKan.homotopySimplicialObject X ⋙
              CategoryTheory.shiftFunctor C.HomotopyCategory (-q) ⋙ G)).d (p + 1) p) ∧
      ∀ X F Y (h : IsFilteredBy X F Y) X' F' Y' (h' : IsFilteredBy X' F' Y')
        (α : SSet.Homotopy F F') (β : SSet.Homotopy Y Y')
        (τ : DoldKan.homotopySimplicialObject X ⟶ DoldKan.homotopySimplicialObject X')
        (σ : ∀ p : ℕ, mk (Y.app _ (nerveEquiv.symm (layerPair p))) ⟶
          mk (Y'.app _ (nerveEquiv.symm (layerPair p)))),
        (smallNerveMap row ▷ Δ[1] ≫ α.h = (sequenceToInt ≫ pairsFromBot _) ▷ Δ[1] ≫ β.h ∧
          (∀ m : ℕ, IsComponent α (AsSmall.up.obj (nonemptyInclusion.obj ⟨(m, op ⦋m⦌), le_refl m⟩))
            (τ.app (op ⦋m⦌))) ∧ ∀ p : ℕ, IsComponent β (layerPair p) (σ p)) → ∀ p : ℕ,
        (CategoryTheory.shiftFunctor C.HomotopyCategory (-(p + q)) ⋙ G).map (σ p) ≫ φ Y' p ≫
            (Θ X' F' Y' h' p).hom =
          φ Y p ≫ (Θ X F Y h p).hom ≫ ((AlgebraicTopology.normalizedMooreComplex A).map
            (Functor.whiskerRight τ
              (CategoryTheory.shiftFunctor C.HomotopyCategory (-q) ⋙ G))).f p := by
  have hf {X F Y} (h : IsFilteredBy (C := C) X F Y) (p : ℕ) : IsIso (φ Y p) := by
    obtain ⟨-, D, -, hY⟩ := h
    exact hφ Y hY.1 p
  refine existsUnique_of_iso (fun X F Y h p ↦ @asIso _ _ _ _ (φ Y p) (hf h p))
    hG fun Θ Θ' hΘ ↦ ?_
  replace hΘ X F Y h p : (Θ' X F Y h p).hom = φ Y p ≫ (Θ X F Y h p).hom := hΘ X F Y h p
  have hΘ' X F Y h p {B} (x : _ ⟶ B) : (Θ' X F Y h p).hom ≫ x = φ Y p ≫ (Θ X F Y h p).hom ≫ x :=
    (congrArg (· ≫ x) (hΘ X F Y h p)).trans (Category.assoc _ _ _)
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun h a ha ↦ ?_, fun {X F Y} h d hd p ↦ ?_, fun h h' α β hαβ τ hτ p ↦ ?_⟩
    · exact (congrArg (_ ≫ ·) (hΘ' _ _ _ h 0 _)).trans (h₁ _ _ _ h a ha)
    · obtain ⟨-, D, -, hY⟩ := id h
      obtain ⟨S, u, hS⟩ := hR Y hY.1
      rw [hΘ, hΘ]
      exact (comp_eq_comp_iff (hf h (p + 1)) (hR' Y hY.1 hd S u hS p)).1 (h₂ _ _ _ h S u hS p)
    · exact (congrArg (_ ≫ ·) (hΘ _ _ _ h' p)).trans ((h₃ _ _ _ h _ _ _ h' α β τ _ ⟨hαβ, hτ,
        fun p ↦ ⟨homEdge β _, homEdge_yoneda β _, (natTransComponent_natTransHom β _).symm⟩⟩
          p).trans (hΘ' _ _ _ h p _).symm)
  · intro h₀
    refine ⟨fun X F Y h a ha ↦ ?_, fun X F Y h S u hS p ↦ ?_,
      fun X F Y h X' F' Y' h' α β τ σ ⟨hαβ, hτ, hσ⟩ p ↦ ?_⟩
    · exact (congrArg (_ ≫ ·) (hΘ' _ _ _ h 0 _)).symm.trans (h₀.zero h a ha)
    · obtain ⟨-, D, -, hY⟩ := id h
      obtain ⟨d, hd⟩ := hY.1.exists_isBoundary hs
      have h₁ := h₀.comp_d h hd p
      rw [hΘ, hΘ] at h₁
      exact (comp_eq_comp_iff (hf h (p + 1)) (hR' Y hY.1 hd S u hS p)).2 h₁
    · have h₁ := h₀.naturality h h' α β hαβ τ hτ p
      have h₂ : σ p = natTransComponent (natTransHom β) (nerveEquiv.symm (layerPair p)) :=
        (hσ p).unique
          ⟨homEdge β _, homEdge_yoneda β _, (natTransComponent_natTransHom β _).symm⟩
      rw [h₂]
      exact (congrArg (_ ≫ ·) (hΘ _ _ _ h' p)).symm.trans (h₁.trans (hΘ' _ _ _ h p _))

/-- The spectral sequence of a simplicial object of a stable quasicategory with a t-structure. -/
theorem simplicialObjectSpectralSequence :
    HASpec.simplicialObjectSpectralSequence.{v, w} := by
  intro C _ (hC : IsStable C)
  refine ⟨exists_isAssociated hC.admitsFiniteColimits, fun X F _ ↦ ?_, exists_isExtension hC, ?_⟩
  · obtain ⟨D, hD⟩ := exists_isExtensionByZero hC.1 (smallNerveMap row ≫ F)
    exact ⟨D, hD.1, fun _ h ↦ hD.2 h⟩
  intro P Q (h : IsTStructure P Q) s hs h₁ h₂ h₃ h₄ h₅ h₆ h₇ hD T below above
    heart Pi₀ _ ι A _ _ π₀ e ⟨τle, τge, hle, hge, hπ⟩ he c π connecting Boundary source target
    transition E Differential next next' Canonical Associated Data normalized first Identification
  replace hs : IsSuspensionSection s :=
    isSuspensionSection_iff.2 ⟨hs.1, fun x ↦ ⟨(hs.2 x).1, (hs.2 x).2.1, (hs.2 x).2.2⟩⟩
  replace hπ : IsDoubleTruncation P Q π₀ := h.isDoubleTruncation_of_shift_zero hC hle hge hπ
  obtain ⟨_, _, _, _, -, H, hG⟩ := hπ.exists_isHomological hC h he hs ι
  let f : ULift.{max w v} ℤ →o WithBot (ULift.{max w v} ℤ) :=
    ⟨WithBot.some, fun _ _ h ↦ WithBot.coe_le_coe.2 h⟩
  let n : ℤ →o ULift.{max w v} ℤ := ⟨ULift.up, fun _ _ h ↦ h⟩
  let G := heartFunctor π₀ e
  have key {Y} (hf : IsGapped (OrderedPairs.map f ≫ Y)) {d} (hd : ∀ {i j k : ULift.{max w v} ℤ}
      (hij : i ≤ j) (hjk : j ≤ k), IsBoundary s (OrderedPairs.map f ≫ Y) hij hjk
        (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl)) (S u) :
      ((hf.spectralObject hs H d hd).homology G).IsAssociated n S u ↔
        Associated (OrderedPairs.map f ≫ Y) S u :=
    hf.isAssociated_iff hs H hd G (hf.exists_homotopy_int_iff hs hd) n
  refine ⟨fun X F Y ⟨hF, D, hD, hY⟩ ↦ ?_, ?_, fun hK hQ X ↦ ⟨?_, fun F Y V ⟨hF, D, hD, hY⟩ hV ↦
    ⟨?_, fun d hd ↦ ?_⟩⟩⟩
  · replace hY : IsExtension D Y := hY
    have hf : IsGapped (OrderedPairs.map f ≫ Y) := hY.1.map f
    obtain ⟨d, hd⟩ := hf.exists_isBoundary hs
    obtain ⟨d', hd'⟩ := hY.1.exists_isBoundary hs
    let a := hY.1.indexIso hs H hd' G f hd n
    refine ⟨?_, fun S u hS p hp q ↦ ?_⟩
    · obtain ⟨S, u, hS⟩ := ((hf.spectralObject hs H d hd).homology G).exists_isAssociated n
      exact ⟨S, u, (key hf hd S u).1 hS⟩
    · have hz := hY.isZero_column (π₀ := π₀) (e := e) hs H hd' (N := -1) fun m hm ↦
        hD.2 m (by omega)
      let Z := (hY.1.spectralObject hs H d' hd').homology G
      have hZ : IsZero (Z.imagePage intToWithBot 1 le_rfl p q) :=
        IsZero.of_epi (factorThruImage (Z.transition intToWithBot 1 le_rfl p q))
          (SpectralObject.isZero_H_of_le hz (show p - 1 ≤ p by omega) (by omega))
      exact hZ.of_iso (u 1 le_rfl p q ≪≫ a.imagePageIso 1 le_rfl p q)
  · intro q
    refine existsUnique_identification hs G q
      (existsUnique_isFirstPageIso ι G hC hs H q) (fun Y r h p q ↦
      E (OrderedPairs.map f ≫ Y) r h p q) (fun Y p ↦ first (Y := Y) p q) (fun Y hY p ↦ ?_)
      (fun Y ↦ Associated (OrderedPairs.map f ≫ Y)) (fun Y hY ↦ ?_) (fun Y hY d hd S u hS p ↦ ?_)
    · have hf := hY.map f
      obtain ⟨d, hd⟩ := hf.exists_isBoundary hs
      exact ((hf.spectralObject hs H d hd).homology G).isIso_factorThruImage_transition_one n p q
    · have hf := hY.map f
      obtain ⟨d, hd⟩ := hf.exists_isBoundary hs
      obtain ⟨S, u, hS⟩ := ((hf.spectralObject hs H d hd).homology G).exists_isAssociated n
      exact ⟨S, u, (key hf hd S u).1 hS⟩
    · have hf := hY.map f
      obtain ⟨d₁, hd₁, hd₂⟩ := IsBoundary.restrict hd f
      have h₁ := factorThruImage_comp_d hf hs H hd₁ G q ((key hf hd₁ S u).2 hS) p
      rw [hd₂] at h₁
      exact h₁
  · obtain ⟨F, hF⟩ := exists_isAssociated hC.admitsFiniteColimits X
    obtain ⟨i, hi⟩ := isCofinal_sequenceShape_smallNerve.{max w v}
    obtain ⟨c, hc, hc'⟩ := HasColimitsOfShape.of_isCofinal hi hK (smallNerveMap row ≫ F)
    obtain ⟨d, hd, hd'⟩ := exists_isPointwiseLeftKan_withTop hc'
    exact hF.exists_isRealization_iff.2 ⟨d, hd.trans hc, hd'⟩
  · exact IsAssociated.exists_isCompatible_of_augmented hF hV.1
  obtain ⟨hd₁, hd₂⟩ := (IsCompatible.isRealization_iff hd hF).1 hV
  refine ⟨⟨hd₁, hd₂⟩, fun leg (hl : ∀ k : ℕ, Represents (nerveEdge (AsSmall.up.map
    (homOfLE (le_top : (k : WithTop ℕ) ≤ ⊤))) ≫ d) (leg k)) S u hS ↦ ?_⟩
  replace hY : IsExtension D Y := hY
  replace hQ : StableUnderColimitsOfShape Q sequenceShape := stableUnderColimitsOfShape_iff.2 hQ
  have hf : IsGapped (OrderedPairs.map f ≫ Y) := hY.1.map f
  obtain ⟨δ, hδ⟩ := hf.exists_isBoundary hs
  obtain ⟨δ', hδ'⟩ := hY.1.exists_isBoundary hs
  replace hS := (key hf hδ S u).2 hS
  let a := hY.1.indexIso hs H hδ' G f hδ n
  let Z := (hY.1.spectralObject hs H δ' hδ').homology G
  have hS' : Z.IsAssociated intToWithBot S fun r h p q ↦ u r h p q ≪≫ a.imagePageIso r h p q :=
    hS.of_indexIso a
  have hz := hY.isZero_column (π₀ := π₀) (e := e) hs H hδ' (N := -1) fun m hm ↦
    hD.2 m (by omega)
  replace hD : IsExtensionByZero (smallNerveMap natToTop ≫ d) D :=
    hd₁ ▸ ⟨hD.1, fun h ↦ hD.2 _ h⟩
  have hc := exists_isColimit_column_of_sequence.{v, w} hC h hK hQ hπ he hY hs H hδ' hD hd₂ hl
  refine ⟨fun p q ↦ ⟨p - -1, fun r hr hrN ↦ SpectralObject.page_d_eq_zero hz
    (u := fun r h p q ↦ u r h p q ≪≫ a.imagePageIso r h p q) hr (sub_le_comm.1 hrN)⟩, fun n ↦ ?_,
    fun p q r₀ h₀ hd₀ ↦ ?_⟩
  · obtain ⟨w, ⟨hc⟩⟩ := hc n
    refine ⟨monotone_imageSubobject (Cocone.mk _ { app m := _, naturality := w }),
      ⟨-1, fun m hm ↦ ?_⟩, nonempty_isColimit_imageSubobject hc⟩
    have h₀ : (π n).map (leg m) = 0 := (hz (-n) m hm).eq_zero_of_src _
    change imageSubobject ((π n).map (leg m)) = ⊥
    rw [h₀, imageSubobject_zero]
  · intro hr hk Page Canon
    obtain ⟨w, ⟨hc⟩⟩ := hc (p + q)
    obtain ⟨_, _⟩ := exists_hasExactColimitsOfShape_nat.{v, w} hC h hK hQ he
    have hd (k : ℕ) := hd₀ (r₀ + k) (hr k) (Int.le_add_of_nonneg_right (Int.natCast_nonneg k))
    refine ⟨?_, fun ε hε ↦ ⟨fun k ↦ SpectralSequence.IsNextPageMap.epi (S := S) (hε k),
      inferInstance, fun Elim hE le ↦ ?_⟩⟩
    · choose ε hε hu using fun k ↦ S.existsUnique_isNextPageMap (hk k) (hd k)
      exact ⟨ε, hε, fun ε' h ↦ funext fun k ↦ hu k _ (h k)⟩
    · have key := SpectralObject.existsUnique_iso_cokernel_imageSubobject hz hS' hc h₀ hd₀ hε hE le
      refine (existsUnique_congr fun Φ ↦ forall_congr' fun k ↦ ?_).1 key
      exact iff_of_eq (congrArg (_ ≫ · = _) (comp_trans_inv
        ((a.factorThruImage_imagePageIso_hom _ _ _ _).trans (Category.id_comp _)) _))

end HABook
