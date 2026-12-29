module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherAlgebra.Stable.FullSubcategory
public import HigherToposTheory.Chapter2.InitialSectionEvaluation
public import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import HigherAlgebra.Fibrations.SectionsOfInnerFibrations
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.LimitClosed
import HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria

/-!
# Sections of fibrations with stable fibers

Let `p : X ⟶ S` be an inner fibration with stable fibers. Suppose that its pullback to each edge of
`S` is a coCartesian fibration that is associated to an exact functor. We show that the
quasicategory of sections of `p` is stable, and that a functor from a stable quasicategory to it is
exact exactly when its composites with the evaluations at the vertices of `S` are exact.

For a set `E` of edges we consider the sections that are coCartesian over each edge in `E`. This
property holds for a zero object and is closed under fibers and cofibers, so these sections form a
stable full subcategory. Restriction to an edge is an exact functor, which reduces the claim to one
edge. There the coCartesian sections form a stable quasicategory with an exact inclusion.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.LimitClosedCatSubcategory
open LeanFormalizations.Quasicategories
open HigherAlgebra.Fibrations HigherAlgebra.Pointed
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

section FullSubcategory

variable {C : SSet.{u}} [C.Quasicategory] {P : ObjectProperty C.HomotopyCategory}

omit [C.Quasicategory] in
private theorem prop_vertex_comp_ι {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ fullSubcategory C P}
    (i j : Fin 2) :
    P (HomotopyCategory.mk ((σ ≫ (fullSubcategory C P).ι).app (op ⦋0⦌)
      (squareShapeVertex i j))) :=
  (mem_fullSubcategory_obj_zero P _).1 (σ.app (op ⦋0⦌) (squareShapeVertex i j)).2

/-- Let a full subcategory of a stable quasicategory be given by a property that is closed under
isomorphisms. If the full subcategory is stable and its inclusion is exact, then it contains a zero
object and it is closed under fibers and cofibers. -/
theorem isClosed_of_isExact_ι (hC : IsStable C) [P.IsClosedUnderIsomorphisms]
    (hP : IsStable (fullSubcategory C P : SSet.{u})) (hι : IsExact (fullSubcategory C P).ι) :
    (∃ z, IsZero C z ∧ P (HomotopyCategory.mk z)) ∧ IsClosedUnderFibers P ∧
      IsClosedUnderCofibers P := by
  have hz : ∃ z, IsZero C z ∧ P (HomotopyCategory.mk z) := by
    obtain ⟨z, hz⟩ := hP.1
    exact ⟨z.1, hι.isZero_app hz, (mem_fullSubcategory_obj_zero P _).1 z.2⟩
  refine ⟨hz, (isClosedUnderFibers_iff hC.hasFiber hz).2 ⟨inferInstance, fun f hf => ?_⟩,
    (isClosedUnderCofibers_iff hC.hasCofiber hz).2 ⟨inferInstance, fun f hf => ?_⟩⟩
  · obtain ⟨σ, hσ, e⟩ := hP.hasFiber (Subcomplex.lift f hf)
    refine ⟨σ ≫ (fullSubcategory C P).ι, hι.isFiberSequence_comp hσ, ?_, prop_vertex_comp_ι 0 0⟩
    exact (congrArg (· ≫ (fullSubcategory C P).ι) e).trans (Subcomplex.lift_ι _ _)
  · obtain ⟨σ, hσ, e⟩ := hP.hasCofiber (Subcomplex.lift f hf)
    refine ⟨σ ≫ (fullSubcategory C P).ι, hι.isCofiberSequence_comp hP hC hσ, ?_,
      prop_vertex_comp_ι 1 1⟩
    exact (congrArg (· ≫ (fullSubcategory C P).ι) e).trans (Subcomplex.lift_ι _ _)

end FullSubcategory

variable {X S : SSet.{u}} {p : X ⟶ S}

private theorem exists_iso_strictFiberSectionEvaluation (p : X ⟶ S) (s : S _⦋0⦌) :
    ∃ γ : vertexSections p ((𝟙 S : S ⟶ S).app _ s) ≅
        pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S),
      sectionVertexEvaluation p (𝟙 S) s ≫ γ.hom = strictFiberSectionEvaluation p s := by
  have key {v w w' : (Δ[0] : SSet.{u}) ⟶ S} (hv : v = w) (h : v ≫ 𝟙 S = w') :
      ∃ γ : sectionSpace p w' ≅ pullback p w,
        sectionSpaceRestrictTo p v h ≫ γ.hom = pointSectionEvaluation p (𝟙 S) w ≫
          eqToHom (congrArg (fun i : (Δ[0] : SSet.{u}) ⟶ S => pullback p i)
            (Category.comp_id w)) := by
    subst hv h
    exact ⟨pointSectionSpaceIso p _ ≪≫ eqToIso (congrArg (fun i : (Δ[0] : SSet.{u}) ⟶ S =>
      pullback p i) (Category.comp_id v)), (Category.assoc _ _ _).symm⟩
  obtain ⟨γ, h⟩ := key (SSet.yonedaEquiv_symm_zero s) (yonedaEquiv_symm_comp_vertex (𝟙 S) s)
  refine ⟨γ, h.trans (pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))⟩
  have h₁ := comp_strictFiberSectionEvaluation_fst p s (𝟙 _)
  have h₂ := pointSectionEvaluation_fst_eq_family p (𝟙 S) (SSet.const s) (𝟙 _)
  rw [Category.id_comp] at h₁ h₂
  rw [Category.assoc, pullback_fst_after_point_cast p (Category.comp_id (SSet.const s)), h₁, h₂,
    ← Category.assoc]
  congr 1

section Sections

variable [InnerFibration p]

private theorem isLocallyCocartesianFibration
    (hF : ∀ e : (Δ[1] : SSet.{u}) ⟶ S, ∃ F,
      (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F ∧ IsExact F) :
    IsLocallyCocartesianFibration p := by
  refine ⟨inferInstance, fun e => ?_⟩
  obtain ⟨F, h, -⟩ := hF e
  let M := strictSectionIntervalCorrespondence (pullback.snd p e)
  have : IsIso M.source := inferInstanceAs (IsIso (𝟙 _))
  have : InnerFibration M.projection := inferInstanceAs (InnerFibration (pullback.snd p e))
  exact M.isCocartesianFibration_of_associatedLeft h

variable (hX : ∀ s : S _⦋0⦌, IsStable (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)))
  (hF : ∀ e : (Δ[1] : SSet.{u}) ⟶ S, ∃ F,
    (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F ∧ IsExact F)

private theorem quasicategory_fiber (s : S _⦋0⦌) :
    (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).Quasicategory :=
  have := HigherToposTheory.quasicategory_stdSimplex 0
  quasicategory_of_innerFibration (pullback.snd p _)

include hX in
private theorem obj_vertexSections (s : S _⦋0⦌) :
    stableCatSubcategory.Obj (vertexSections p s) :=
  stableCatSubcategory.obj_of_iso (pointSectionSpaceIso p _ ≪≫ eqToIso (congrArg
    (fun i : (Δ[0] : SSet.{u}) ⟶ S => pullback p i) (SSet.yonedaEquiv_symm_zero s))).symm
      (stableCatSubcategory_obj_iff.2 ⟨quasicategory_fiber s, hX s⟩)

include hX hF in
private theorem mor_of_isAssociatedLeft (e : (Δ[1] : SSet.{u}) ⟶ S)
    (F : correspondenceFiber (pullback.snd p e) 0 ⟶ correspondenceFiber (pullback.snd p e) 1)
    (h : (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F) :
    stableCatSubcategory.Mor F := by
  obtain ⟨F', h', hF'⟩ := hF e
  have h₀ := stableCatSubcategory.obj_pullback_edge_vertex (obj_vertexSections hX) e
  have := (h₀ (SSet.const (stdSimplex.obj₀Equiv.symm 0))).1
  have := (h₀ (SSet.const (stdSimplex.obj₀Equiv.symm 1))).1
  refine (stableCatSubcategory_mor_iff (h₀ _).2 (h₀ _).2).2 ((isExact_iff_of_areHomotopic
    (ColimitPreservingSubcategoryCriteria.areHomotopic_of_isAssociatedLeft _
      ((isLocallyCocartesianFibration hF).2 e) h' h)).1 hF')

include hX hF in
private theorem sectionsIn {T : SSet.{u}} (g : T ⟶ S) : stableCatSubcategory.SectionsIn p g :=
  sectionsIn_of_edges_of_innerFibration (obj_vertexSections hX)
    (stableCatSubcategory.sectionsIn_edge (isLocallyCocartesianFibration hF)
      (obj_vertexSections hX) (mor_of_isAssociatedLeft hX hF)) T g

include hX hF in
/-- Let `p` be an inner fibration with stable fibers. If the pullback of `p` to each edge has an
exact associated functor, then the quasicategory of sections of `p` is stable. -/
theorem isStable_sectionSpace : IsStable (sectionSpace p (𝟙 S)) :=
  (sectionsIn hX hF (𝟙 S)).1.2

include hX hF in
/-- A functor from a stable quasicategory to the sections of `p` is exact exactly when its
composites with the evaluations at the vertices of the base are exact. -/
theorem isExact_sectionSpace_iff {C : SSet.{u}} [C.Quasicategory] (hC : IsStable C)
    (f : C ⟶ sectionSpace p (𝟙 S)) :
    IsExact f ↔ ∀ s, IsExact (f ≫ strictFiberSectionEvaluation p s) := by
  have h := sectionsIn hX hF (𝟙 S)
  have := h.1.1
  rw [← stableCatSubcategory_mor_iff hC h.1.2, h.2 ⟨inferInstance, hC⟩]
  refine forall_congr' fun s => ?_
  obtain ⟨γ, hγ⟩ := exists_iso_strictFiberSectionEvaluation p s
  have := quasicategory_fiber (p := p) s
  rw [← stableCatSubcategory_mor_iff hC (hX s), ← hγ, ← Category.assoc,
    stableCatSubcategory.mor_comp_iso_iff γ (obj_vertexSections hX _)]

include hX hF in
/-- Evaluation of sections at a vertex of the base is an exact functor. -/
theorem isExact_strictFiberSectionEvaluation (s : S _⦋0⦌) :
    IsExact (strictFiberSectionEvaluation p s) := by
  have h := sectionsIn hX hF (𝟙 S)
  have := h.1.1
  have := (isExact_sectionSpace_iff hX hF h.1.2 (𝟙 _)).1 (.id _) s
  rwa [Category.id_comp] at this

/-- Restriction of sections to an edge. -/
private noncomputable def edgeRestriction (p : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ S) :
    sectionSpace p (𝟙 S) ⟶ correspondenceSections (pullback.snd p e) :=
  sectionSpaceRestrictTo p e (Category.comp_id e) ≫
    sectionSpaceBaseChange p e (𝟙 _) e (Category.id_comp e)

private abbrev edgeProperty (p : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ S) :
    ObjectProperty (correspondenceSections (pullback.snd p e)).HomotopyCategory := fun w =>
  LeanFormalizations.Quasicategories.IsCocartesianEdge (pullback.snd p e)
    (LeanFormalizations.Quasicategories.sectionEdge (pullback.snd p e) (𝟙 _)
      (HomotopyCategory.objEquiv w))

omit [InnerFibration p] in
private theorem edgeProperty_iff (e : (Δ[1] : SSet.{u}) ⟶ S) {K : SSet.{u}}
    (σ : K ⟶ sectionSpace p (𝟙 S)) (k : K _⦋0⦌) :
    edgeProperty p e (HomotopyCategory.mk ((σ ≫ edgeRestriction p e).app _ k)) ↔
      HigherToposTheory.IsCocartesianEdge (pullback.snd p e)
        (HigherToposTheory.sectionEdge p (σ.app _ k) e) := by
  rw [isCocartesianEdge_iff_shared, ← sectionEdge_eq_restrict_baseChange]
  rfl

include hX hF in
private theorem obj_correspondenceSections (e : (Δ[1] : SSet.{u}) ⟶ S) :
    stableCatSubcategory.Obj (correspondenceSections (pullback.snd p e)) :=
  stableCatSubcategory.obj_of_iso (asIso (sectionSpaceBaseChange p e (𝟙 _) e (Category.id_comp e)))
    (sectionsIn hX hF e).1

include hX hF in
private theorem isExact_edgeRestriction (e : (Δ[1] : SSet.{u}) ⟶ S) :
    IsExact (edgeRestriction p e) := by
  have h := sectionsIn hX hF (𝟙 S)
  have h' := sectionsIn hX hF e
  have h'' := obj_correspondenceSections hX hF e
  have := h.1.1
  have := h''.1
  exact (stableCatSubcategory_mor_iff h.1.2 h''.2).1 (stableCatSubcategory.mor_comp
    (mor_sectionSpaceRestrictTo (obj_vertexSections hX) h h' _ _)
    (stableCatSubcategory.mor_of_iso
      (asIso (sectionSpaceBaseChange p e (𝟙 _) e (Category.id_comp e))) h'.1))

private theorem isClosedUnderIsomorphisms_edgeProperty (e : (Δ[1] : SSet.{u}) ⟶ S) :
    (edgeProperty p e).IsClosedUnderIsomorphisms := ⟨fun {v w} i hv => by
  induction v
  induction w
  exact isCocartesianEdge_sectionEdge_of_iso _ i hv⟩

include hX hF in
private theorem isClosed_edgeProperty (e : (Δ[1] : SSet.{u}) ⟶ S) :
    (∃ z, IsZero _ z ∧ edgeProperty p e (HomotopyCategory.mk z)) ∧
      IsClosedUnderFibers (edgeProperty p e) ∧ IsClosedUnderCofibers (edgeProperty p e) := by
  have h₀ := stableCatSubcategory.obj_pullback_edge_vertex (obj_vertexSections hX) e
  obtain ⟨h, h', -⟩ := stableCatSubcategory.cocartesianSections_mem (pullback.snd p e)
    ((isLocallyCocartesianFibration hF).2 e) (h₀ _) (h₀ _) (mor_of_isAssociatedLeft hX hF e)
  have hS := obj_correspondenceSections hX hF e
  have := hS.1
  have := isClosedUnderIsomorphisms_edgeProperty (p := p) e
  have := h.1
  exact isClosed_of_isExact_ι hS.2 h.2 ((stableCatSubcategory_mor_iff h.2 hS.2).1 h')

include hX hF in
/-- For a set `E` of edges of the base, the property of a section to be coCartesian over each edge
in `E` holds for a zero object and is closed under fibers and cofibers. -/
theorem isClosed_cocartesianOnEdges (E : Set ((Δ[1] : SSet.{u}) ⟶ S)) :
    (∃ z, IsZero (sectionSpace p (𝟙 S)) z ∧ cocartesianOnEdges p E (HomotopyCategory.mk z)) ∧
      IsClosedUnderFibers (cocartesianOnEdges p E) ∧
      IsClosedUnderCofibers (cocartesianOnEdges p E) := by
  have hS := sectionsIn hX hF (𝟙 S)
  have := hS.1.1
  have hG := isExact_edgeRestriction hX hF
  have hP := isClosed_edgeProperty hX hF
  refine ⟨?_, fun σ hσ h₀ h₁ e he => ?_, fun σ hσ h₀ h₁ e he => ?_⟩
  · obtain ⟨z, hz⟩ := hS.1.2.1
    refine ⟨z, hz, fun e he => ?_⟩
    obtain ⟨⟨z', hz', h⟩, -⟩ := hP e
    have := (obj_correspondenceSections hX hF e).1
    have := isClosedUnderIsomorphisms_edgeProperty (p := p) e
    have h' := (hG e).isZero_app hz
    obtain ⟨i⟩ := nonempty_iso_of_isZero hz' h'
    have k := edgeProperty_iff e (𝟙 (sectionSpace p (𝟙 S))) z
    rw [Category.id_comp] at k
    exact k.1 ((edgeProperty p e).prop_of_iso i h)
  · exact (edgeProperty_iff e σ _).1 ((hP e).2.1 _ ((hG e).isFiberSequence_comp hσ)
      ((edgeProperty_iff e σ _).2 (h₀ e he)) ((edgeProperty_iff e σ _).2 (h₁ e he)))
  · exact (edgeProperty_iff e σ _).1 ((hP e).2.2 _ ((hG e).isCofiberSequence_comp hS.1.2
      (obj_correspondenceSections hX hF e).2 hσ)
      ((edgeProperty_iff e σ _).2 (h₀ e he)) ((edgeProperty_iff e σ _).2 (h₁ e he)))

include hX hF in
/-- For a set `E` of edges of the base, the sections that are coCartesian over each edge in `E`
form a stable quasicategory. -/
theorem isStable_edgeCocartesianSections (E : Set ((Δ[1] : SSet.{u}) ⟶ S)) :
    IsStable (edgeCocartesianSections p E : SSet.{u}) := by
  have hS := sectionsIn hX hF (𝟙 S)
  have := hS.1.1
  obtain ⟨h, h', h''⟩ := isClosed_cocartesianOnEdges hX hF E
  exact hS.1.2.fullSubcategory_of_isClosed h h' h''

end Sections

end HigherAlgebra.Stable
