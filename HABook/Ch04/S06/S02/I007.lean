module

public import HASpec.Ch04.S06.S02.I007
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.FiberFinalObjects
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.OverMappingRestriction
-- Use the shared section-space description of the family represented by a vertex.
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.SectionSpacePostcomposition

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Quasicategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge fullSubcategory fullSubcategory_quasicategory
  mem_fullSubcategory_obj_zero overMappingSpace overMappingSpaceVertexEquiv
  sectionSpaceRestrictTo sectionSpaceHomEquiv_restrictTo)
open HigherToposTheory.PointwiseKanExtension (quasicategory_sectionSpace_of_innerFibration)
open HigherToposTheory.SimplicialMap.IsCategoricalFibration (of_categoricalFibrations)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv sectionSpacePostcompose
  sectionSpaceHomEquiv_comp_postcompose)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HABook

section

variable {A S M N C : SSet.{u}}

local notation "Maps" a:arg b:arg => overMappingSpace (Over.mk a) (Over.mk b)

private noncomputable abbrev vertex {p : M ⟶ S} {q : N ⟶ S} (F : M ⟶ N) (h : F ≫ q = p) :
    (Maps p q) _⦋0⦌ :=
  (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q)).symm (Over.homMk F h)

private noncomputable abbrev underlying {p : M ⟶ S} {q : N ⟶ S} (x : (Maps p q) _⦋0⦌) : M ⟶ N :=
  (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q) x).left

private theorem underlying_vertex {p : M ⟶ S} {q : N ⟶ S} (F : M ⟶ N) (h : F ≫ q = p) :
    underlying (vertex F h) = F := by
  unfold underlying vertex
  rw [Equiv.apply_symm_apply]
  rfl

private def linear {p : M ⟶ S} {q : N ⟶ S} {i : A ⟶ S}
    (θ : pullback p i ⟶ pullback q i) (F : M ⟶ N) : Prop :=
  F ≫ q = p ∧
  (∀ e : (Δ[1] : SSet.{u}) ⟶ M, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)) ∧
  pullback.fst p i ≫ F = θ ≫ pullback.fst q i

variable (i : A ⟶ S) [Mono i] (p : M ⟶ S) (q : N ⟶ S)

private theorem restrict_vertex (F : M ⟶ N) (hF : F ≫ q = p)
    (θ : pullback p i ⟶ pullback q i) (hθ : θ ≫ pullback.snd q i = pullback.snd p i)
    (w : pullback.fst p i ≫ F = θ ≫ pullback.fst q i) :
    (overMappingRestriction i p q).app (op ⦋0⦌) (vertex F hF) = vertex θ hθ := by
  apply (overMappingSpaceVertexEquiv (Over.mk (pullback.snd p i))
    (Over.mk (pullback.snd q i))).injective
  apply Over.OverMorphism.ext
  apply (cancel_mono (pullback.fst q i)).1
  rw [overMappingRestriction_vertex]
  exact (congrArg (pullback.fst p i ≫ ·) (underlying_vertex F hF)).trans
    (w.trans (congrArg (· ≫ pullback.fst q i) (underlying_vertex θ hθ)).symm)

private theorem linear_vertices (hR : categoricalFibrations (overMappingRestriction i p q))
    (θ : pullback p i ⟶ pullback q i) (hθ : θ ≫ pullback.snd q i = pullback.snd p i) :
    let R := overMappingRestriction i p q
    let b : (Δ[0] : SSet.{u}) ⟶ _ := SSet.const (vertex θ hθ)
    let L := fullSubcategory (pullback R b) fun x ↦
      linear θ (underlying ((pullback.fst R b).app (op ⦋0⦌) (HomotopyCategory.objEquiv x)))
    Nonempty (L : SSet.{u}).Quasicategory ∧ ∀ F : M ⟶ N,
      linear θ F ↔ ∃ x : (L : SSet.{u}) _⦋0⦌,
        underlying ((L.ι ≫ pullback.fst R b).app (op ⦋0⦌) x) = F := by
  intro R b L
  have : InnerFibration R :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration
      (of_categoricalFibrations hR)
  have : (pullback R b).Quasicategory := quasicategory_pullback_const R (vertex θ hθ)
  refine ⟨⟨fullSubcategory_quasicategory _⟩, fun F ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · have w : (SSet.const (vertex F h.1) : (Δ[0] : SSet.{u}) ⟶ _) ≫ R = 𝟙 _ ≫ b := by
      rw [SSet.const_comp, Category.id_comp, restrict_vertex i p q F h.1 θ hθ h.2.2]
    let l := pullback.lift _ _ w
    let x := SSet.yonedaEquiv l
    have hx : underlying ((pullback.fst R b).app (op ⦋0⦌) x) = F := by
      change underlying ((pullback.fst R b).app (op ⦋0⦌) (SSet.yonedaEquiv l)) = F
      rw [← SSet.yonedaEquiv_comp, show l ≫ pullback.fst R b = _ from pullback.lift_fst _ _ w,
        SSet.yonedaEquiv_const, underlying_vertex]
    refine ⟨⟨x, (mem_fullSubcategory_obj_zero _ x).2 ?_⟩, hx⟩
    exact hx.symm ▸ h
  · rintro ⟨x, rfl⟩
    exact (mem_fullSubcategory_obj_zero _ _).1 x.property

-- On vertices, whiskering in the category of maps over A is ordinary composition.
private theorem whisker_vertex {a : M ⟶ A} {b : N ⟶ A} {r : C ⟶ A}
    (α : M ⟶ C) (δ : C ⟶ N) (hα : α ≫ r = a) (hδ : δ ≫ b = r)
    (k : C ⟶ C) (hk : k ≫ r = r) (θ : M ⟶ N) (hθ : θ ≫ b = a) (w : α ≫ k ≫ δ = θ) :
    (sectionSpaceRestrictTo r α hα ≫ sectionSpacePostcompose r b δ hδ a).app (op ⦋0⦌)
      (vertex k hk) = vertex θ hθ := by
  apply SSet.yonedaEquiv.symm.injective
  apply (sectionSpaceHomEquiv b a Δ[0]).injective
  apply Subtype.ext
  rw [← SSet.yonedaEquiv_symm_comp, ← Category.assoc (SSet.yonedaEquiv.symm _),
    sectionSpaceHomEquiv_comp_postcompose, sectionSpaceHomEquiv_restrictTo]
  have fam {X Y : SSet.{u}} {d : X ⟶ A} {e : Y ⟶ A} (f : X ⟶ Y) (h : f ≫ e = d) :
      (sectionSpaceHomEquiv e d Δ[0] (SSet.yonedaEquiv.symm (vertex f h))).val =
        CartesianMonoidalCategory.fst _ _ ≫ f :=
    HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply (Over.mk d) (Over.mk e)
      (Over.homMk f h)
  rw [fam k hk, fam θ hθ, ← Category.assoc (α ▷ _),
    CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, Category.assoc, w]

-- Lift an equivalence from the restriction of a map to a prescribed vertex.
private theorem lift_restriction [N.Quasicategory] [S.Quasicategory] (hq : categoricalFibrations q)
    (F : M ⟶ N) (hF : F ≫ q = p)
    (hc : ∀ e : (Δ[1] : SSet.{u}) ⟶ M, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F))
    (θ : pullback p i ⟶ pullback q i) (hθ : θ ≫ pullback.snd q i = pullback.snd p i)
    (d : Edge ((overMappingRestriction i p q).app (op ⦋0⦌) (vertex F hF)) (vertex θ hθ))
    (hd : IsIso (homMk d)) :
    ∃ (H : M ⟶ N) (hH : linear θ H), ∃ e : Edge (vertex F hF) (vertex H hH.1), IsIso (homMk e) := by
  have : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration
    (of_categoricalFibrations hq)
  have : (Maps p q).Quasicategory := quasicategory_sectionSpace_of_innerFibration q p
  have : (Maps (pullback.snd p i) (pullback.snd q i)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration (pullback.snd q i) (pullback.snd p i)
  let R := overMappingRestriction i p q
  obtain ⟨y, e, he, hR⟩ := ((isCategoricalFibration_iff_exists_edge R).1
    (of_categoricalFibrations (categoricalFibrations_overMappingRestriction i p q hq))).2
      _ _ d ((isEquivalenceEdge_edge_iff d).2 hd)
  have hy : R.app (op ⦋0⦌) y = vertex θ hθ :=
    (e.map R).tgt_eq.symm.trans
      ((congrArg ((Maps (pullback.snd p i) (pullback.snd q i)).δ 0) hR).trans d.tgt_eq)
  have he' := (isEquivalenceEdge_edge_iff e).1 he
  obtain ⟨f, rfl⟩ := (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q)).symm.surjective y
  have hf : f.left ≫ q = p := Over.w f
  have hlin : linear θ f.left := by
    refine ⟨hf, ?_, ?_⟩
    -- A pointwise equivalence preserves the set of edges carried to coCartesian edges.
    · have : (Over.mk q).left.Quasicategory := ‹N.Quasicategory›
      obtain ⟨T, -, ht⟩ := exists_homotopy_of_iso
        (X := Over.mk p) (Y := Over.mk q) (asIso (homMk e))
      intro a ha
      have h := isCocartesianEdge_comp_iff_of_homotopy (q := q) T ht a
      unfold vertex at h
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
      exact h.mp (hc a ha)
    · have h := overMappingRestriction_vertex i p q
        ((overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q)).symm f)
      unfold R at hy
      rw [hy, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
      exact h.symm
  exact ⟨f.left, hlin, e, he'⟩

-- Whisker the middle equivalence by the two outside identifications before lifting.
private theorem rectify [N.Quasicategory] [S.Quasicategory] (hq : categoricalFibrations q)
    (F : M ⟶ N) (hF : F ≫ q = p)
    (hc : ∀ e : (Δ[1] : SSet.{u}) ⟶ M, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F))
    (r : C ⟶ A) (α : pullback p i ⟶ C) (δ : C ⟶ pullback q i)
    (hα : α ≫ r = pullback.snd p i) (hδ : δ ≫ pullback.snd q i = r)
    (k : C ⟶ C) (hk : k ≫ r = r) (w : pullback.fst p i ≫ F = (α ≫ k ≫ δ) ≫ pullback.fst q i)
    (e : Edge (vertex k hk) (vertex (𝟙 C) (Category.id_comp r))) (he : IsIso (homMk e)) :
    ∃ (H : M ⟶ N) (hH : linear (α ≫ δ) H), ∃ d : Edge (vertex F hF) (vertex H hH.1),
      IsIso (homMk d) := by
  let E := sectionSpaceRestrictTo r α hα ≫ sectionSpacePostcompose r (pullback.snd q i) δ hδ
    (pullback.snd p i)
  have h₀ : (α ≫ k ≫ δ) ≫ pullback.snd q i = pullback.snd p i := by
    rw [Category.assoc, Category.assoc, hδ, hk, hα]
  have h₁ : (α ≫ δ) ≫ pullback.snd q i = pullback.snd p i := by rw [Category.assoc, hδ, hα]
  have src := (whisker_vertex α δ hα hδ k hk _ h₀ rfl).trans
    (restrict_vertex i p q F hF _ h₀ w).symm
  have tgt := whisker_vertex α δ hα hδ (𝟙 C) (Category.id_comp r) _ h₁
    (by rw [Category.id_comp])
  have : IsIso (homMk (e.map E)) := by
    rw [← mapHomotopyCategory_map_homMk]
    exact Functor.map_isIso _ _
  refine lift_restriction i p q hq F hF hc _ h₁ ((e.map E).ofEq src tgt) ?_
  have : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration
    (of_categoricalFibrations hq)
  have := quasicategory_sectionSpace_of_innerFibration (pullback.snd q i) (pullback.snd p i)
  exact HigherToposTheory.isIso_homMk_of_edge_eq (e.map E) _ rfl inferInstance

end

/-- Higher Algebra, Definition 4.6.2.7. The linear functors form a full subcategory
of a strict fiber. A composite can be moved into the required fiber by lifting the
given equivalence between the two middle identifications and the identity. -/
theorem linearFunctorsCategory : HASpec.linearFunctorsCategory.{u} := by
  unfold HASpec.linearFunctorsCategory
  intro inert ρ operad fib AssocHom assocId assocComp assocCat assocProj AssocNerve assocMap
    LMObj LMHom lmId lmComp lmCat lmToAssoc assocToLM LMNerve lmMap i FunOver overMap
    IsCLinear restrict
  have : LMNerve.Quasicategory := @CategoryTheory.Nerve.quasicategory LMObj lmCat
  -- Forgetting the module labels retracts the inclusion of the associative operators.
  have : Mono i := by
    let j := @nerveMap LMObj FinitePointed.{u} lmCat assocCat lmToAssoc
    exact mono_of_mono_fac (show i ≫ j = 𝟙 AssocNerve from rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro M N C _ _ _ p q r α β _ hq _ hα hβ _ _
    have hR := categoricalFibrations_overMappingRestriction i p q hq.1.categoricalFibrations
    exact linear_vertices i p q hR (α ≫ β)
      (by rw [Category.assoc, hβ, hα])
  · intro M _ p _
    exact ⟨Category.id_comp p, fun e h ↦ by rwa [Category.comp_id], by simp⟩
  · intro M N P C _ _ _ _ p q s r α β γ δ F G _ _ hs _ hα hβ hγ hδ _ _ _ _
      v v' h Flinear Glinear
    obtain ⟨e, he⟩ := h
    refine rectify i p s hs.1.categoricalFibrations (F ≫ G)
      (by rw [Category.assoc, Glinear.1, Flinear.1]) ?_ r α δ hα hδ
      (β ≫ γ) (by rw [Category.assoc, hγ, hβ]) ?_ e he
    · intro a ha
      rw [← Category.assoc]
      exact Glinear.2.1 _ (Flinear.2.1 _ ha)
    · rw [← Category.assoc, Flinear.2.2, Category.assoc, Glinear.2.2]
      simp only [Category.assoc]

end HABook
