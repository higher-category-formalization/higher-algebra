module

public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter6.FiniteLimitCompletionRestriction
import HigherAlgebra.Quasicategory.FunctorSubcategories
import HigherAlgebra.Quasicategory.PrecompositionHomotopies
import HigherAlgebra.Quasicategory.RestrictedEquivalences
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.LeftKanExtensionComparison
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms

/-!
# Restriction equivalences between full subcategories of functors

Let `f : X ⟶ Y` be a map of simplicial sets and `E` an ∞-category. Let `P` and `Q` be properties of
functors `Y ⟶ E` and `X ⟶ E`. We say that `f` restricts equivalently (`RestrictsEquivalently`) if
restriction along `f` is an equivalence from the full subcategory of the functors with property `P`
to the full subcategory of the functors with property `Q`.

These maps satisfy the two-out-of-three property. We show that one may impose a further condition on
the functors on `X` (`RestrictsEquivalently.of_and`), that an equivalence `f` restricts equivalently
(`RestrictsEquivalently.of_categoricalEquivalences`), and that `f` may be replaced by a map `g` if
there is a natural transformation from `f` to `g` that the functors with property `P` send to
equivalences (`RestrictsEquivalently.of_homotopy`).
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors restrictFunctors_ι
  restrictFunctors_ι_assoc)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-! ### General facts on restriction -/

/-- Restriction along an isomorphism is an isomorphism between the full subcategories of functors
with corresponding properties. -/
theorem isIso_restrictFunctors {A B E : SSet.{u}} (i : A ⟶ B) [IsIso i] {P : (B ⟶ E) → Prop}
    {Q : (A ⟶ E) → Prop} (h : ∀ F, P F ↔ Q (i ≫ F)) :
    IsIso (restrictFunctors i fun F ↦ (h F).1) := by
  refine ⟨restrictFunctors (inv i) fun F hF ↦ (h _).2 (by rwa [IsIso.hom_inv_id_assoc]), ?_, ?_⟩
  · rw [← cancel_mono (functorSubcategory B E P).ι, Category.assoc, restrictFunctors_ι,
      restrictFunctors_ι_assoc, ← NatTrans.comp_app, ← pre_map, IsIso.inv_hom_id, pre_id,
      NatTrans.id_app, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (functorSubcategory A E Q).ι, Category.assoc, restrictFunctors_ι,
      restrictFunctors_ι_assoc, ← NatTrans.comp_app, ← pre_map, IsIso.hom_inv_id, pre_id,
      NatTrans.id_app, Category.comp_id, Category.id_comp]

/-- A map of full subcategories of functors that is given by restriction along `f`. -/
theorem exists_eq_restrictFunctors {A B E : SSet.{u}} {f : A ⟶ B} {P : (B ⟶ E) → Prop}
    {Q : (A ⟶ E) → Prop}
    {φ : (functorSubcategory B E P : SSet.{u}) ⟶ (functorSubcategory A E Q : SSet.{u})}
    (hφ : φ ≫ (functorSubcategory A E Q).ι =
      (functorSubcategory B E P).ι ≫ (MonoidalClosed.pre f).app E) :
    ∃ h : ∀ F, P F → Q (f ≫ F), φ = restrictFunctors f h := by
  have h (F : B ⟶ E) (hF : P F) : Q (f ≫ F) := by
    let v : (functorSubcategory B E P : SSet.{u}) _⦋0⦌ := ⟨functionSpaceVertexEquiv B E F,
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change P ((functionSpaceVertexEquiv B E).symm (functionSpaceVertexEquiv B E F))
        rwa [Equiv.symm_apply_apply])⟩
    have h₁ := property_of_hom φ v
    have h₂ : (φ.app (op ⦋0⦌) v).1 = functionSpaceVertexEquiv A E (f ≫ F) := by
      change (φ ≫ (functorSubcategory A E Q).ι).app (op ⦋0⦌) v = _
      rw [hφ, ← functionSpaceVertexEquiv_pre]
      rfl
    change Q ((functionSpaceVertexEquiv A E).symm (φ.app (op ⦋0⦌) v).1) at h₁
    rwa [h₂, Equiv.symm_apply_apply] at h₁
  exact ⟨h, by rw [← cancel_mono (functorSubcategory A E Q).ι, hφ, restrictFunctors_ι]⟩

/-! ### Restriction equivalences -/

variable {X Y Z E : SSet.{u}}

/-- Restriction along `f` is an equivalence from the functors with property `P` to the functors with
property `Q`. -/
@[expose] def RestrictsEquivalently (f : X ⟶ Y) (P : (Y ⟶ E) → Prop) (Q : (X ⟶ E) → Prop) : Prop :=
  ∃ h : ∀ G, P G → Q (f ≫ G), categoricalEquivalences (restrictFunctors f h)

/-- If restriction along `f` is an equivalence between full subcategories of functors, then each
functor in the target is equivalent to a restriction. -/
theorem RestrictsEquivalently.exists_areHomotopic {A B E : SSet.{u}} [E.Quasicategory]
    {f : A ⟶ B} {P : (B ⟶ E) → Prop} {Q : (A ⟶ E) → Prop} (hf : RestrictsEquivalently f P Q)
    {F : A ⟶ E} (hF : Q F) : ∃ G, P G ∧ AreHomotopic (f ≫ G) F := by
  obtain ⟨h, hf⟩ := hf
  have := quasicategory_ihom A E
  have := quasicategory_ihom B E
  have : (functorSubcategory A E Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (functorSubcategory B E P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hEss := ((HigherToposTheory.SimplicialMap.isGeometricEquivalence_iff _).1
    (IsCategoricalEquivalence.of_categoricalEquivalences _ hf)).2
  let vF : (functorSubcategory A E Q : SSet.{u}) _⦋0⦌ := ⟨functionSpaceVertexEquiv A E F,
    (mem_fullSubcategory_obj_zero _ _).2 (by
      change Q ((functionSpaceVertexEquiv A E).symm (functionSpaceVertexEquiv A E F))
      rwa [Equiv.symm_apply_apply])⟩
  obtain ⟨vG, ⟨iso⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk vF)
  obtain ⟨uG, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective vG
  obtain ⟨G, hG⟩ := (functionSpaceVertexEquiv B E).surjective uG.1
  have hPG : P ((functionSpaceVertexEquiv B E).symm uG.1) :=
    (mem_fullSubcategory_obj_zero _ _).1 uG.2
  rw [← hG, Equiv.symm_apply_apply] at hPG
  refine ⟨G, hPG, (areHomotopic_iff_nonempty_iso _ _).2 ?_⟩
  have e := (mapHomotopyCategory (functorSubcategory A E Q).ι).mapIso iso
  have hsrc : (functorSubcategory A E Q).ι.app (op ⦋0⦌) ((restrictFunctors f h).app (op ⦋0⦌) uG) =
      functionSpaceVertexEquiv A E (f ≫ G) :=
    (ConcreteCategory.congr_hom (congr_app (restrictFunctors_ι f h) (op ⦋0⦌)) uG).trans (by
      change ((MonoidalClosed.pre f).app E).app (op ⦋0⦌) uG.1 = _
      rw [← hG, functionSpaceVertexEquiv_pre])
  exact ⟨(eqToIso (congrArg HomotopyCategory.mk hsrc)).symm ≪≫ e⟩

variable {f g : X ⟶ Y} {k : Y ⟶ Z} {P P' : (Y ⟶ E) → Prop} {Q Q' : (X ⟶ E) → Prop}
  {R : (Z ⟶ E) → Prop}

/-- A restriction equivalence is a categorical equivalence over restriction on all functors. -/
theorem RestrictsEquivalently.exists_isCategoricalEquivalence [E.Quasicategory]
    (hf : RestrictsEquivalently f P Q) :
    ∃ φ : (functorSubcategory Y E P : SSet.{u}) ⟶ (functorSubcategory X E Q : SSet.{u}),
      φ ≫ (functorSubcategory X E Q).ι =
        (functorSubcategory Y E P).ι ≫ (MonoidalClosed.pre f).app E ∧
      IsCategoricalEquivalence φ :=
  have := quasicategory_ihom X E
  have := quasicategory_ihom Y E
  have : (functorSubcategory X E Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (functorSubcategory Y E P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  ⟨_, restrictFunctors_ι _ _, .of_categoricalEquivalences _ hf.choose_spec⟩

/-- Restriction equivalences compose. -/
theorem RestrictsEquivalently.comp (hk : RestrictsEquivalently k R P)
    (hf : RestrictsEquivalently f P Q) : RestrictsEquivalently (f ≫ k) R Q := by
  obtain ⟨h, he⟩ := hk
  obtain ⟨h', he'⟩ := hf
  refine ⟨fun G hG ↦ by rw [Category.assoc]; exact h' _ (h G hG), ?_⟩
  rw [← restrictFunctors_comp k f h h']
  exact categoricalEquivalences.comp_mem _ _ he he'

/-- If `f ≫ k` and `f` restrict equivalently, then so does `k`. -/
theorem RestrictsEquivalently.of_comp_left (hf : RestrictsEquivalently f P Q)
    (hk : RestrictsEquivalently (f ≫ k) R Q) (h : ∀ G, R G → P (k ≫ G)) :
    RestrictsEquivalently k R P := by
  obtain ⟨h', he'⟩ := hf
  obtain ⟨h'', he''⟩ := hk
  refine ⟨h, categoricalEquivalences.of_postcomp _ _ he' ?_⟩
  rwa [restrictFunctors_comp k f h h' h'']

variable [E.Quasicategory]

/-- If `f ≫ k` and `k` restrict equivalently, then so does `f`. -/
theorem RestrictsEquivalently.of_comp_right (hk : RestrictsEquivalently k R P)
    (hf : RestrictsEquivalently (f ≫ k) R Q)
    (hQ : ∀ {G₁ G₂ : X ⟶ E}, AreHomotopic G₁ G₂ → Q G₁ → Q G₂) : RestrictsEquivalently f P Q := by
  have h' (G) (hG : P G) : Q (f ≫ G) := by
    obtain ⟨G', hG', h⟩ := hk.exists_areHomotopic hG
    exact hQ (h.comp_left f) (by rw [← Category.assoc]; exact hf.choose G' hG')
  obtain ⟨h, he⟩ := hk
  obtain ⟨h'', he''⟩ := hf
  refine ⟨h', categoricalEquivalences.of_precomp _ _ he ?_⟩
  rwa [restrictFunctors_comp k f h h' h'']

/-- One may impose a homotopy invariant condition on the functors on the source of `f`, and the
corresponding condition on the functors on its target. -/
theorem RestrictsEquivalently.of_and (hf : RestrictsEquivalently f P Q)
    (hP : ∀ G, P' G ↔ P G ∧ Q' (f ≫ G)) (hQ : ∀ G, Q' G → Q G)
    (hQ' : ∀ {G₁ G₂ : X ⟶ E}, AreHomotopic G₁ G₂ → Q' G₁ → Q' G₂) :
    RestrictsEquivalently f P' Q' := by
  obtain ⟨h, he⟩ := hf
  refine ⟨fun G hG ↦ ((hP G).1 hG).2, ?_⟩
  have : ((ihom Y).obj E).Quasicategory := quasicategory_ihom Y E
  have : ((ihom X).obj E).Quasicategory := quasicategory_ihom X E
  have : (functorSubcategory Y E P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (functorSubcategory X E Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let R : ObjectProperty ((ihom X).obj E).HomotopyCategory := fun z ↦
    Q' ((functionSpaceVertexEquiv X E).symm (HomotopyCategory.objEquiv z))
  have : R.IsClosedUnderIsomorphisms := ⟨by
    intro a b i ha
    induction a using HomotopyCategory.rec with | mk a =>
    induction b using HomotopyCategory.rec with | mk b =>
    refine hQ' ?_ ha
    obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv X E).surjective a
    obtain ⟨G, rfl⟩ := (functionSpaceVertexEquiv X E).surjective b
    change AreHomotopic ((functionSpaceVertexEquiv X E).symm (functionSpaceVertexEquiv X E F))
      ((functionSpaceVertexEquiv X E).symm (functionSpaceVertexEquiv X E G))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, areHomotopic_iff_functionSpaceIsoClass_eq]
    exact Quotient.sound ⟨i⟩⟩
  obtain ⟨φ, hφ, hφe⟩ := exists_categoricalEquivalences_of_le (Q := R) (restrictFunctors_ι f h) he
    (P := fun z ↦ P' ((functionSpaceVertexEquiv Y E).symm (HomotopyCategory.objEquiv z)))
    (fun _ _ hx v ↦ ((hP _).1 (hx v)).1) (fun _ _ hx v ↦ hQ _ (hx v))
    fun ⟨x, hx⟩ ↦ by
      obtain ⟨G, rfl⟩ := (functionSpaceVertexEquiv Y E).surjective x
      change P' ((functionSpaceVertexEquiv Y E).symm (functionSpaceVertexEquiv Y E G)) ↔
        Q' ((functionSpaceVertexEquiv X E).symm (((pre f).app E).app _ _))
      have hG := (mem_fullSubcategory_obj_zero _ _).1 hx
      change P ((functionSpaceVertexEquiv Y E).symm (functionSpaceVertexEquiv Y E G)) at hG
      rw [Equiv.symm_apply_apply] at hG
      rw [functionSpaceVertexEquiv_symm_pre, Equiv.symm_apply_apply, hP]
      exact and_iff_right hG
  rwa [show restrictFunctors f _ = φ from
    (cancel_mono (functorSubcategory X E Q').ι).1 ((restrictFunctors_ι f _).trans hφ.symm)]

/-- A categorical equivalence restricts equivalently to the functors with a homotopy invariant
property. -/
theorem RestrictsEquivalently.of_categoricalEquivalences (hf : categoricalEquivalences f)
    (hP : ∀ G, P G ↔ Q (f ≫ G))
    (hQ : ∀ {G₁ G₂ : X ⟶ E}, AreHomotopic G₁ G₂ → Q G₁ → Q G₂) : RestrictsEquivalently f P Q := by
  refine .of_and (P := fun _ ↦ True) (Q := fun _ ↦ True) ⟨fun _ _ ↦ trivial, ?_⟩
    (fun G ↦ by simpa using hP G) (fun _ _ ↦ trivial) hQ
  have h₁ := isIso_functorSubcategory_ι (K := X) (C := E) (R := fun _ ↦ True) fun _ ↦ trivial
  have h₂ := isIso_functorSubcategory_ι (K := Y) (C := E) (R := fun _ ↦ True) fun _ ↦ trivial
  refine categoricalEquivalences.of_postcomp _ (functorSubcategory X E fun _ ↦ True).ι
    (categoricalEquivalences.of_isIso _) ?_
  rw [restrictFunctors_ι]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    ((SSet.categoricalEquivalences_iff_pre f).1 hf E)

/-- If the functors with property `P` send the components of a natural transformation from `f` to
`g` to equivalences, then the restrictions along `f` and `g` are equivalent. -/
private theorem areHomotopic_restrictFunctors (H : SSet.Homotopy f g)
    (hH : ∀ F, P F → ∀ x : X _⦋0⦌, IsEquivalenceEdge ((lift (SSet.const x) (𝟙 Δ[1]) ≫ H.h) ≫ F))
    (hf : ∀ F, P F → Q (f ≫ F)) (hg : ∀ F, P F → Q (g ≫ F)) :
    AreHomotopic (restrictFunctors f hf) (restrictFunctors g hg) := by
  have := quasicategory_ihom X E
  refine SliceClassification.areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ ?_
  change AreHomotopic (restrictFunctors f hf ≫ (functorSubcategory X E Q).ι)
    (restrictFunctors g hg ≫ (functorSubcategory X E Q).ι)
  rw [restrictFunctors_ι, restrictFunctors_ι]
  refine areHomotopic_comp_pre_of_isIso H _ fun m x ↦ (EdgeClass.isEquivalenceEdge_edge_iff _).1 ?_
  have h := hH ((functionSpaceVertexEquiv Y E).symm m.1)
    ((mem_fullSubcategory_obj_zero _ _).1 m.2) x
  rwa [← SliceClassification.homEdge_yoneda, SSet.yonedaEquiv_symm_comp] at h

/-- Let `H` be a natural transformation from `f` to `g` that the functors with property `P` send to
natural equivalences. Then `f` restricts equivalently if and only if `g` does. -/
theorem RestrictsEquivalently.iff_of_homotopy (H : SSet.Homotopy f g)
    (hH : ∀ F, P F → ∀ x : X _⦋0⦌, IsEquivalenceEdge ((lift (SSet.const x) (𝟙 Δ[1]) ≫ H.h) ≫ F))
    (hQ : ∀ {G₁ G₂ : X ⟶ E}, AreHomotopic G₁ G₂ → Q G₁ → Q G₂) :
    RestrictsEquivalently f P Q ↔ RestrictsEquivalently g P Q := by
  have : ((ihom X).obj E).Quasicategory := quasicategory_ihom X E
  have : ((ihom Y).obj E).Quasicategory := quasicategory_ihom Y E
  have : (functorSubcategory X E Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (functorSubcategory Y E P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have h (F) (hF : P F) : AreHomotopic (f ≫ F) (g ≫ F) := by
    have h := LeftKanExtensionComparison.areHomotopic_of_forall_isIsoAt (H := H.h ≫ F) fun x ↦ by
      change IsEquivalenceEdge (_ ≫ H.h ≫ F)
      rw [← Category.assoc]
      exact hH F hF x
    rwa [← Category.assoc, ← Category.assoc, H.h₀, H.h₁] at h
  refine ⟨fun ⟨hf, he⟩ ↦ ?_, fun ⟨hg, he⟩ ↦ ?_⟩
  · have hg (F) (hF : P F) : Q (g ≫ F) := hQ (h F hF) (hf F hF)
    exact ⟨hg,
      categoricalEquivalences_of_areHomotopic (areHomotopic_restrictFunctors H hH hf hg) he⟩
  · have hf (F) (hF : P F) : Q (f ≫ F) := hQ (h F hF).symm (hg F hF)
    exact ⟨hf,
      categoricalEquivalences_of_areHomotopic (areHomotopic_restrictFunctors H hH hf hg).symm he⟩

/-- If `f` restricts equivalently, then so does every map that is homotopic to `f`. -/
theorem RestrictsEquivalently.of_areHomotopic [Y.Quasicategory] (hfg : AreHomotopic f g)
    (hQ : ∀ {G₁ G₂ : X ⟶ E}, AreHomotopic G₁ G₂ → Q G₁ → Q G₂)
    (h : RestrictsEquivalently f P Q) : RestrictsEquivalently g P Q := by
  obtain ⟨H, hH⟩ := hfg.exists_homotopy
  refine (iff_of_homotopy H (fun F _ x ↦ ?_) hQ).1 h
  rw [← SliceClassification.homEdge_yoneda]
  refine UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor ?_ F
  exact (EdgeClass.isEquivalenceEdge_edge_iff _).2 (hH x)

end HigherAlgebra.Quasicategory
