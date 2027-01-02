module

public import HigherAlgebra.Quasicategory.DiscreteCommaLimits
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.MarkedSimplicialSet.LocalFibrations
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.CocartesianReflectionFamily
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherAlgebra.Quasicategory.MapsOverPrecomposition
import HigherAlgebra.Quasicategory.NerveCommaObject
-- The collage of a functor and its properties are private there.
import all HigherAlgebra.Quasicategory.NerveSectionRestriction
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.OrdinaryCorrespondences
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.ToposSectionLimits
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# Sections over a coCartesian fibration and restriction along a functor

Let `d : Q ⟶ N(E)` be a coCartesian fibration, let `G : C ⥤ E` be a functor, and let `q : X ⟶ Q` be
a categorical fibration. Suppose that the arrows from an object `x` of `E` to the objects `G c`
factor in exactly one way through a given family of such arrows, and that `X` has the limits
relative to `q` of the corresponding discrete diagrams over `Q`. We prove that restriction to the
base change `Q ×_{N(E)} N(C)` is an equivalence on the sections of `q` that send the coCartesian
lifts of the given arrows to coCartesian edges. For the identity of `N(E)` this is
`categoricalEquivalences_restriction_nerveMap`.

The proof is the proof for `N(E)` after base change along `d`. The collage of `G` retracts to `E`.
We pull `Q` back to the collage. There the sections are right Kan extensions of their restrictions
to the part over `C`, because the coCartesian lifts of a left anodyne family form a left anodyne
family (`IsLeftAnodyneFamily.of_comp`).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge fullSubcategory
  isIso_homMk_iff_nonempty_invStruct nerveEdge nerveNatTransCylinder nerveVertex overMappingSpace
  overMappingSpaceVertexEquiv sectionSpaceRestrictTo simplicialLeftCone trivialKanFibrations)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.OrdinaryCorrespondence (Collage)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C E : Type u} [SmallCategory C] [SmallCategory E] {S X Q : SSet.{u}}

/-! ### Edges -/

section Edges

private theorem nerveEdge_id (x : E) : nerveEdge (𝟙 x) = SSet.const (nerveVertex x) := by
  apply SSet.yonedaEquiv.injective
  exact (Equiv.apply_symm_apply _ _).trans (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

private theorem isIso_homMk_edgeMk {a b : E} (f : a ⟶ b) [IsIso f] :
    IsIso (homMk (nerve.edgeMk f)) :=
  (HigherToposTheory.isIso_homMk_nerve_iff _).2 (by rwa [nerve.homEquiv_edgeMk])

private theorem isIso_homMk_map {Y Z : SSet.{u}} [Y.Quasicategory] [Z.Quasicategory] (k : Y ⟶ Z)
    {x y : Y _⦋0⦌} (e : Edge x y) (he : IsIso (homMk e)) : IsIso (homMk (e.map k)) :=
  ((isIso_homMk_iff_nonempty_invStruct _).1 he).elim fun i ↦
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨i.map k⟩

/-- An edge that is coCartesian over an equivalence is an equivalence. -/
private theorem isIso_homMk_of_isCocartesianEdge {Y Z : SSet.{u}} [Y.Quasicategory]
    [Z.Quasicategory] (k : Y ⟶ Z) [InnerFibration k] {x y : Y _⦋0⦌} (e : Edge x y)
    (he : IsCocartesianEdge k (SSet.yonedaEquiv.symm e.edge)) (h : IsIso (homMk (e.map k))) :
    IsIso (homMk e) :=
  (isIso_homMk_iff_nonempty_invStruct _).2
    (nonempty_invStruct_of_isCocartesianEdge e he ((isIso_homMk_iff_nonempty_invStruct _).1 h))

/-- Let `a` and `b` be coCartesian edges with the same source and the same image. If a map sends
`a` to a coCartesian edge, then it sends `b` to a coCartesian edge. -/
private theorem isCocartesianEdge_comp_of_eq {B D : SSet.{u}} [B.Quasicategory] [D.Quasicategory]
    [X.Quasicategory] [S.Quasicategory] {r : B ⟶ D} [InnerFibration r] {p : X ⟶ S}
    [InnerFibration p] (F : B ⟶ X) {a b : (Δ[1] : SSet.{u}) ⟶ B} (ha : IsCocartesianEdge r a)
    (hb : IsCocartesianEdge r b) (h : a ≫ r = b ≫ r)
    (hs : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ b) (hF : IsCocartesianEdge p (a ≫ F)) :
    IsCocartesianEdge p (b ≫ F) := by
  let α := Edge.mk' (SSet.yonedaEquiv a)
  let β : Edge (B.δ 1 (SSet.yonedaEquiv a)) _ := Edge.mk (SSet.yonedaEquiv b)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, hs]) rfl
  have hα : SSet.yonedaEquiv.symm α.edge = a := Equiv.symm_apply_apply _ _
  have hβ : SSet.yonedaEquiv.symm β.edge = b := Equiv.symm_apply_apply _ _
  obtain ⟨k, hk, ⟨τ⟩, -⟩ := exists_invStruct_of_isCocartesianEdge (p := r) α β (by rwa [hα])
    (by rwa [hβ]) ((SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_comp _ _)))
  have hk' := isIso_homMk_map F k ((isIso_homMk_iff_nonempty_invStruct _).2 hk)
  have hc := (isCocartesianEdge_iff_of_compStruct (p := p) (τ.map F) (by
    rw [← hα, SSet.yonedaEquiv_symm_comp] at hF
    exact hF)).1 (isCocartesianEdge_of_isIso_homMk p (k.map F))
  rw [← hβ, SSet.yonedaEquiv_symm_comp]
  exact hc

/-- Consecutive edges over the nerve of a category have a composite over the composite arrow. -/
private theorem exists_comp_nerveEdge {B : SSet.{u}} (r : B ⟶ nerve E) [InnerFibration r]
    {a b : (Δ[1] : SSet.{u}) ⟶ B} (h : stdSimplex.δ 0 ≫ a = stdSimplex.δ 1 ≫ b) {x y z : E}
    {f : x ⟶ y} {g : y ⟶ z} (ha : a ≫ r = nerveEdge f) (hb : b ≫ r = nerveEdge g) :
    ∃ (x' y' z' : B _⦋0⦌) (α : Edge x' y') (β : Edge y' z') (γ : Edge x' z'),
      SSet.yonedaEquiv.symm α.edge = a ∧ SSet.yonedaEquiv.symm β.edge = b ∧
        SSet.yonedaEquiv.symm γ.edge ≫ r = nerveEdge (f ≫ g) ∧
          Nonempty (Edge.CompStruct α β γ) := by
  let α := Edge.mk' (SSet.yonedaEquiv a)
  let β : Edge (B.δ 0 (SSet.yonedaEquiv a)) _ := Edge.mk (SSet.yonedaEquiv b)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, h]) rfl
  have hα : (α.map r).edge = (nerve.edgeMk f).edge :=
    (SSet.yonedaEquiv_comp _ _).symm.trans (SSet.yonedaEquiv.symm_apply_eq.1 ha.symm).symm
  have hβ : (β.map r).edge = (nerve.edgeMk g).edge :=
    (SSet.yonedaEquiv_comp _ _).symm.trans (SSet.yonedaEquiv.symm_apply_eq.1 hb.symm).symm
  obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  obtain ⟨γ, hγ, hγ'⟩ := exists_compStruct_map_eq r α β
    (c := Edge.mk (nerve.edgeMk (f ≫ g)).edge
      ((nerve.edgeMk (f ≫ g)).src_eq.trans ((nerve.edgeMk f).src_eq.symm.trans
        ((congrArg _ hα).symm.trans (α.map r).src_eq)))
      ((nerve.edgeMk (f ≫ g)).tgt_eq.trans ((nerve.edgeMk g).tgt_eq.symm.trans
        ((congrArg _ hβ).symm.trans (β.map r).tgt_eq))))
    (Edge.CompStruct.mk τ.simplex (τ.d₂.trans hα.symm) (τ.d₀.trans hβ.symm) τ.d₁)
  exact ⟨_, _, _, α, β, γ, Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _,
    (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm hγ'), hγ⟩

end Edges

/-! ### The collage over a coCartesian fibration -/

section Collage

variable (d : Q ⟶ nerve E) (G : C ⥤ E)

/-- The pullback of `d` to the collage of `G`. -/
private noncomputable abbrev Total : SSet.{u} := pullback (nerveMap (collageRetraction G)) d

/-- The projection to the collage. -/
private noncomputable abbrev proj : Total d G ⟶ nerve (Collage (arrowsTo G)) := pullback.fst _ _

/-- The projection to `Q`. -/
private noncomputable abbrev retr : Total d G ⟶ Q := pullback.snd _ _

private theorem arrow_comp_retraction {x : E} {c : C} (f : x ⟶ G.obj c) :
    nerveEdge (collageArrow G f) ≫ nerveMap (collageRetraction G) = nerveEdge f :=
  nerveEdge_comp_nerveMap (collageRetraction G) _

private theorem comp_retr_comp {K : SSet.{u}} (e : K ⟶ Total d G) :
    (e ≫ retr d G) ≫ d = (e ≫ proj d G) ≫ nerveMap (collageRetraction G) := by
  rw [Category.assoc, Category.assoc, pullback.condition]

variable {d} (hd : IsCocartesianFibration d)

include hd

private theorem isCocartesianEdge_proj_iff (e : (Δ[1] : SSet.{u}) ⟶ Total d G) :
    IsCocartesianEdge (proj d G) e ↔ IsCocartesianEdge d (e ≫ retr d G) :=
  HigherToposTheory.CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hd
    (IsPullback.of_hasPullback _ _).flip e

private theorem innerFibration_base : InnerFibration d :=
  ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge d).1 hd).1

private theorem isCocartesianFibration_proj : IsCocartesianFibration (proj d G) :=
  HigherToposTheory.isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip hd

variable {G} [Q.Quasicategory]

omit hd in
/-- The edge from the left copy to the right copy of a vertex over `G c`. -/
private noncomputable def unitEdge {c : C} {y : Q _⦋0⦌}
    (h : d.app (op ⦋0⦌) y = nerveVertex (G.obj c)) : (Δ[1] : SSet.{u}) ⟶ Total d G :=
  pullback.lift (nerveEdge (collageArrow G (𝟙 (G.obj c)))) (SSet.const y) (by
    rw [arrow_comp_retraction, nerveEdge_id, SSet.const_comp, h])

omit [Q.Quasicategory] in
private theorem isCocartesianEdge_unitEdge {c : C} {y : Q _⦋0⦌}
    (h : d.app (op ⦋0⦌) y = nerveVertex (G.obj c)) :
    IsCocartesianEdge (proj d G) (unitEdge h) := by
  have := innerFibration_base hd
  rw [isCocartesianEdge_proj_iff G hd, unitEdge, pullback.lift_snd]
  exact (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_const d y)

variable [X.Quasicategory] [S.Quasicategory] {v : Q ⟶ S} {p : X ⟶ S} [InnerFibration p]

/-- Let `f : G c ⟶ G b` be the identity up to an isomorphism of `C`. If `F` sends the coCartesian
edges over the arrow of `f` in the collage to coCartesian edges, then `F` sends the edges from the
left copy to the right copy of an object over `G c` to equivalences. -/
private theorem isIso_homMk_unitEdge {F : Total d G ⟶ X} (hF : F ≫ p = retr d G ≫ v) {c b : C}
    {f : G.obj c ⟶ G.obj b} {g : b ⟶ c} [IsIso g] (w : f ≫ G.map g = 𝟙 _)
    (hF' : ∀ e : (Δ[1] : SSet.{u}) ⟶ Total d G, e ≫ proj d G = nerveEdge (collageArrow G f) →
      IsCocartesianEdge (proj d G) e → IsCocartesianEdge p (e ≫ F))
    {y : Q _⦋0⦌} (h : d.app (op ⦋0⦌) y = nerveVertex (G.obj c)) :
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (unitEdge h ≫ F)))) := by
  have := innerFibration_base hd
  have hq := isCocartesianFibration_proj G hd
  have := innerFibration_base hq
  have : (Total d G).Quasicategory := quasicategory_of_innerFibration (proj d G)
  have : IsIso f := by
    rw [← IsIso.eq_comp_inv, Category.id_comp] at w
    rw [w]
    infer_instance
  let β := Edge.mk' (SSet.yonedaEquiv (unitEdge h))
  have hβ : SSet.yonedaEquiv.symm β.edge = unitEdge h := Equiv.symm_apply_apply _ _
  have hβ' : (proj d G).app _ β.edge = (nerve.edgeMk (collageArrow G (𝟙 (G.obj c)))).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, hβ]
    exact pullback.lift_fst _ _ _
  obtain ⟨y', α, hα, hαc⟩ := exists_cocartesian_edge hq (nerve.edgeMk (collageArrow G f))
    (x := (Total d G).δ 1 (SSet.yonedaEquiv (unitEdge h))) (by
      rw [← (β.map (proj d G)).src_eq]
      exact (congrArg ((nerve _).δ 1) hβ').trans (nerve.edgeMk _).src_eq)
  have hα' : SSet.yonedaEquiv.symm α.edge ≫ proj d G = nerveEdge (collageArrow G f) := by
    rw [SSet.yonedaEquiv_symm_comp, hα]
    rfl
  -- the unit edge is the composite of `α` and an equivalence
  obtain ⟨τ⟩ : Nonempty (Edge.CompStruct (nerve.edgeMk (collageArrow G f))
      (nerve.edgeMk ((collageRight G).map g)) (nerve.edgeMk (collageArrow G (𝟙 (G.obj c))))) :=
    (nerve.nonempty_compStruct_iff _ _ _).2 ((collageArrow_comp_collageRight_map G f g).trans
      (congrArg (collageArrow G) w))
  obtain ⟨k, hk, ⟨σ⟩⟩ := exists_edge_of_compStruct (p := proj d G) hαc β τ hα hβ'
  have h₁ : IsIso (homMk k) := by
    refine isIso_homMk_of_isCocartesianEdge (proj d G) k
      ((isCocartesianEdge_iff_of_compStruct σ hαc).2 (hβ.symm ▸ isCocartesianEdge_unitEdge hd h)) ?_
    exact HigherToposTheory.isIso_homMk_of_edge_eq _ _ hk.symm (isIso_homMk_edgeMk _)
  have h₂ : IsIso (homMk (α.map (retr d G))) := by
    refine isIso_homMk_of_isCocartesianEdge d _ ?_ ?_
    · have h := (isCocartesianEdge_proj_iff G hd _).1 hαc
      rwa [SSet.yonedaEquiv_symm_comp] at h
    · refine HigherToposTheory.isIso_homMk_of_edge_eq (nerve.edgeMk f) _ ?_ (isIso_homMk_edgeMk _)
      apply SSet.yonedaEquiv.symm.injective
      refine (arrow_comp_retraction G f).symm.trans ?_
      rw [← hα', ← comp_retr_comp, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      rfl
  have h₃ : IsIso (homMk (α.map F)) := by
    refine isIso_homMk_of_isCocartesianEdge p _ ?_ ?_
    · have h := hF' _ hα' hαc
      rwa [SSet.yonedaEquiv_symm_comp] at h
    · refine HigherToposTheory.isIso_homMk_of_edge_eq _ _ ?_ (isIso_homMk_map v _ h₂)
      exact (congrArg (fun k : Total d G ⟶ S ↦ k.app _ α.edge) hF).symm
  have h₄ := @IsIso.comp_isIso _ _ _ _ _ _ _ h₃ (isIso_homMk_map F k h₁)
  rw [homMk_comp_homMk (σ.map F)] at h₄
  exact HigherToposTheory.isIso_homMk_of_edge_eq _ _ (SSet.yonedaEquiv_comp _ _).symm h₄

omit [Q.Quasicategory] in
/-- Let `F` send the coCartesian edges over the arrow of `f : x ⟶ G c` in the collage to coCartesian
edges, and the edge from the left copy to the right copy of every object over `G c` to an
equivalence. Then the restriction of `F` to the left copy of `Q` sends the coCartesian edges over
`f` to coCartesian edges. -/
private theorem isCocartesianEdge_left_comp {F : Total d G ⟶ X} {i : Q ⟶ Total d G}
    (hi : i ≫ proj d G = d ≫ nerveMap (collageLeft G)) (hi' : i ≫ retr d G = 𝟙 Q)
    {x : E} {c : C} {f : x ⟶ G.obj c}
    (hF : ∀ e : (Δ[1] : SSet.{u}) ⟶ Total d G, e ≫ proj d G = nerveEdge (collageArrow G f) →
      IsCocartesianEdge (proj d G) e → IsCocartesianEdge p (e ≫ F))
    (hu : ∀ (y : Q _⦋0⦌) (h : d.app (op ⦋0⦌) y = nerveVertex (G.obj c)),
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (unitEdge h ≫ F)))))
    {e : (Δ[1] : SSet.{u}) ⟶ Q} (he : e ≫ d = nerveEdge f) (hc : IsCocartesianEdge d e) :
    IsCocartesianEdge p (e ≫ i ≫ F) := by
  have := innerFibration_base hd
  have := innerFibration_base (isCocartesianFibration_proj G hd)
  have : (Total d G).Quasicategory := quasicategory_of_innerFibration (proj d G)
  have hy : d.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e)) = nerveVertex (G.obj c) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, he, δ_zero_nerveEdge, SSet.yonedaEquiv_const]
  have hi₁ : (e ≫ i) ≫ proj d G = nerveEdge ((collageLeft G).map f) := by
    rw [Category.assoc, hi, reassoc_of% he, nerveEdge_comp_nerveMap]
  have hi₂ : (e ≫ i) ≫ retr d G = e := by rw [Category.assoc, hi', Category.comp_id]
  obtain ⟨_, _, _, α, β, γ, hα, hβ, hγ, ⟨τ⟩⟩ := exists_comp_nerveEdge (proj d G) (a := e ≫ i)
    (b := unitEdge hy) (by
      apply pullback.hom_ext
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hi₁).trans ?_)
        rw [δ_zero_nerveEdge, Category.assoc, unitEdge, pullback.lift_fst, δ_one_nerveEdge]
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hi₂).trans ?_)
        rw [Category.assoc, unitEdge, pullback.lift_snd, SSet.comp_const]
        exact SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm)
    hi₁ (pullback.lift_fst _ _ _)
  have hγc : IsCocartesianEdge (proj d G) (SSet.yonedaEquiv.symm γ.edge) := by
    rw [isCocartesianEdge_proj_iff G hd, SSet.yonedaEquiv_symm_comp]
    refine (isCocartesianEdge_iff_of_compStruct (τ.map (retr d G)) ?_).1 ?_
    · change IsCocartesianEdge d (SSet.yonedaEquiv.symm ((retr d G).app _ α.edge))
      rwa [← SSet.yonedaEquiv_symm_comp, hα, hi₂]
    · change IsCocartesianEdge d (SSet.yonedaEquiv.symm ((retr d G).app _ β.edge))
      rw [← SSet.yonedaEquiv_symm_comp, hβ, unitEdge, pullback.lift_snd]
      exact (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
        (LeanFormalizations.Quasicategories.isCocartesianEdge_const d _)
  have hβF : IsIso (homMk (β.map F)) := by
    refine HigherToposTheory.isIso_homMk_of_edge_eq _ _ ?_ (hu _ hy)
    change SSet.yonedaEquiv _ = F.app _ β.edge
    rw [SSet.yonedaEquiv_comp, ← hβ, Equiv.apply_symm_apply]
  have h := isCocartesianEdge_first (q := p) (τ.map F) (by
    have h := hF _ (hγ.trans (congrArg nerveEdge
      ((collageLeft_map_comp_collageArrow G f (𝟙 _)).trans
        (congrArg (collageArrow G) (Category.comp_id _))))) hγc
    rwa [SSet.yonedaEquiv_symm_comp] at h)
  rw [← Category.assoc, ← hα, SSet.yonedaEquiv_symm_comp]
  exact h

omit hd [Q.Quasicategory] in
private theorem vertexAt_zero {B : SSet.{u}} (x : B _⦋0⦌) :
    vertexAt x 0 = SSet.HomotopyCategory.mk x := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  simp [vertexAt, h]

omit hd [Q.Quasicategory] in
/-- The right copy of the base change of `Q` to `C` is a full simplicial subset. -/
private theorem exists_iso_fullSubcategory {A : SSet.{u}} {k : A ⟶ nerve C} {s : A ⟶ Q}
    (sq : IsPullback k s (nerveMap G) d) {t : A ⟶ Total d G}
    (ht : t ≫ proj d G = k ≫ nerveMap (collageRight G)) (ht' : t ≫ retr d G = s) :
    ∃ e : A ≅ (fullSubcategory (Total d G)
        ((nerveImage (collageRight G)).inverseImage (SSet.mapHomotopyCategory (proj d G))) :
          SSet.{u}), e.hom ≫ (fullSubcategory _ _).ι = t := by
  obtain ⟨κ, hκ⟩ := exists_nerve_iso_fullSubcategory _ (collageRight_injective G)
  have sq' : IsPullback t k (proj d G) (nerveMap (collageRight G)) :=
    IsPullback.of_right (h₁₂ := retr d G) (h₂₁ := nerveMap (collageRight G))
      (h₂₂ := nerveMap (collageRetraction G)) (v₁₃ := d)
      (ht'.symm ▸ sq.flip) ht (IsPullback.of_hasPullback _ _).flip
  let T := (nerveImage (collageRight G)).inverseImage (SSet.mapHomotopyCategory (proj d G))
  let l := SSet.Subcomplex.lift ((fullSubcategory (Total d G) T).ι ≫ proj d G)
    (HigherToposTheory.range_le_fullSubcategory_of_vertices (nerveImage (collageRight G)) _
      fun x ↦ (HigherToposTheory.mem_fullSubcategory_obj_zero _ x.1).1 x.2)
  have hl : (fullSubcategory (Total d G) T).ι ≫ proj d G =
      (l ≫ κ.inv) ≫ nerveMap (collageRight G) := by
    rw [← hκ, Category.assoc, κ.inv_hom_id_assoc, SSet.Subcomplex.lift_ι]
  let a : A ⟶ (fullSubcategory (Total d G) T : SSet.{u}) := SSet.Subcomplex.lift t
    (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      change nerveImage (collageRight G) (SSet.HomotopyCategory.mk ((t ≫ proj d G).app _ x))
      rw [ht]
      exact ⟨(k.app _ x).obj 0, ComposableArrows.ext₀ rfl⟩)
  have ha : a ≫ (fullSubcategory (Total d G) T).ι = t := SSet.Subcomplex.lift_ι _ _
  refine ⟨⟨a, sq'.lift _ _ hl, sq'.hom_ext ?_ ?_, ?_⟩, ha⟩
  · rw [Category.assoc, sq'.lift_fst, ha, Category.id_comp]
  · rw [Category.assoc, sq'.lift_snd, Category.id_comp]
    have : Mono (nerveMap (collageRight G)) := by rw [← hκ]; infer_instance
    rw [← cancel_mono (nerveMap (collageRight G)), Category.assoc, ← hl, reassoc_of% ha, ht]
  · rw [← cancel_mono (fullSubcategory (Total d G) T).ι, Category.assoc, ha, sq'.lift_fst,
      Category.id_comp]

omit [Q.Quasicategory] in
/-- The collage over `Q` computes the right Kan extensions along `G`. -/
private theorem exists_computesRightKanExtensions {q : X ⟶ Q} [InnerFibration (q ≫ v)]
    {J : E → Type u} {c : ∀ x, J x → C} (f : ∀ x j, x ⟶ G.obj (c x j))
    (hf : ∀ (x : E) (b : C) (g : x ⟶ G.obj b), ∃! y : Σ j, (c x j ⟶ b), f x y.1 ≫ G.map y.2 = g)
    (hlim : ∀ (x : E) (k : simplicialLeftCone (nerve (Discrete (J x))) ⟶ X),
      (∀ j, ((discreteConeLeg j ≫ k) ≫ q) ≫ d = nerveEdge (f x j)) →
      (∀ j, IsCocartesianEdge d ((discreteConeLeg j ≫ k) ≫ q)) →
      (∀ j, IsCocartesianEdge (q ≫ v) (discreteConeLeg j ≫ k)) → IsRelativeLimitDiagram q k)
    (hex : ∀ (x : E) (y : Q _⦋0⦌) (e : J x → ((Δ[1] : SSet.{u}) ⟶ Q)) (z : J x → X _⦋0⦌),
      (∀ j, stdSimplex.δ 1 ≫ e j = SSet.const y ∧ e j ≫ d = nerveEdge (f x j) ∧
        IsCocartesianEdge d (e j) ∧ SSet.const (z j) ≫ q = stdSimplex.δ 0 ≫ e j) →
      ∃ (w : X _⦋0⦌) (g : J x → ((Δ[1] : SSet.{u}) ⟶ X)), q.app (op ⦋0⦌) w = y ∧
        ∀ j, stdSimplex.δ 1 ≫ g j = SSet.const w ∧ stdSimplex.δ 0 ≫ g j = SSet.const (z j) ∧
          g j ≫ q = e j ∧ IsCocartesianEdge (q ≫ v) (g j)) :
    ∃ (I : OutsideVertex ((nerveImage (collageRight G)).inverseImage
        (SSet.mapHomotopyCategory (proj d G))) → Type u)
      (e : ∀ x, I x → ((Δ[1] : SSet.{u}) ⟶ Total d G)),
      ComputesRightKanExtensions _ q (retr d G) (q ≫ v) e ∧
        ∀ F : Total d G ⟶ X, (∀ x i, IsCocartesianEdge (q ≫ v) (e x i ≫ F)) ↔
          ∀ x j (a : (Δ[1] : SSet.{u}) ⟶ Total d G),
            a ≫ proj d G = nerveEdge (collageArrow G (f x j)) →
            IsCocartesianEdge (proj d G) a → IsCocartesianEdge (q ≫ v) (a ≫ F) := by
  have := innerFibration_base hd
  have hq := isCocartesianFibration_proj G hd
  have := innerFibration_base hq
  have : (Total d G).Quasicategory := quasicategory_of_innerFibration (proj d G)
  let T := (nerveImage (collageRight G)).inverseImage (SSet.mapHomotopyCategory (proj d G))
  have hout (x : OutsideVertex T) :
      ∃ y : E, (proj d G).app _ x.val = nerveVertex ((collageLeft G).obj y) := by
    obtain ⟨b, hb⟩ : ∃ b, (proj d G).app _ x.val = nerveVertex b :=
      ⟨_, (nerveEquiv.symm_apply_apply _).symm⟩
    obtain y | c := b
    · exact ⟨y, hb⟩
    · refine (x.property ?_).elim
      rw [vertexAt_zero]
      change nerveImage (collageRight G) (SSet.HomotopyCategory.mk ((proj d G).app _ x.val))
      rw [← vertexAt_zero]
      exact hb ▸ (nerveImage_vertexAt_iff G _).2 ⟨c, rfl⟩
  choose y hy using hout
  have hl (x : OutsideVertex T) (j : J (y x)) :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq).2
      (nerveEdge (collageArrow G (f (y x) j))) (SSet.const x.val)
      (by rw [SSet.const_comp, hy, δ_one_nerveEdge])
  choose e he₁ he₂ he₃ using hl
  have hr (x : OutsideVertex T) (j : J (y x)) : (e x j ≫ retr d G) ≫ d = nerveEdge (f (y x) j) := by
    rw [comp_retr_comp, he₂, arrow_comp_retraction]
  have hrc (x : OutsideVertex T) (j : J (y x)) : IsCocartesianEdge d (e x j ≫ retr d G) :=
    (isCocartesianEdge_proj_iff G hd _).1 (he₃ x j)
  refine ⟨fun x ↦ J (y x), e, ⟨fun x ↦ ?_, fun x k _ hk hq ↦ ?_, fun x z hz ↦ ?_⟩, fun F ↦
    ⟨fun h x j a ha hc ↦ ?_, fun h x j ↦ h _ _ _ (he₂ x j) (he₃ x j)⟩⟩
  · refine IsLeftAnodyneFamily.of_comp (r := proj d G) (T' := nerveImage (collageRight G))
      (hy x) (fun b ↦ Iff.rfl) (he₁ x) (he₃ x) ?_
    rw [funext (he₂ x)]
    refine isLeftAnodyneFamily_nerveEdge (collageRight_injective G) _ fun b g ↦ ?_
    refine (existsUnique_congr fun k ↦ ?_).2 (hf (y x) b g)
    rw [collageArrow_comp_collageRight_map]
    exact Iff.rfl
  · refine hlim (y x) k (fun j ↦ ?_) (fun j ↦ ?_) hq
    · rw [hk, hr]
    · rw [hk]
      exact hrc x j
  · exact hex (y x) _ _ z fun j ↦
      ⟨by rw [← Category.assoc, he₁, SSet.const_comp], hr x j, hrc x j, hz j⟩
  · -- the source of `a` is outside the right copy
    let w := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ a)
    have hw : (proj d G).app _ w = nerveVertex ((collageLeft G).obj x) := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, ha, δ_one_nerveEdge, SSet.yonedaEquiv_const]
    have hwT : ¬ T (vertexAt w 0) := fun h ↦ by
      rw [vertexAt_zero] at h
      change nerveImage (collageRight G) (SSet.HomotopyCategory.mk ((proj d G).app _ w)) at h
      rw [← vertexAt_zero, hw] at h
      obtain ⟨b, hb⟩ := (nerveImage_vertexAt_iff G _).1 h
      cases hb
    obtain rfl : y ⟨w, hwT⟩ = x :=
      Sum.inl.inj (congrArg nerveEquiv ((hy ⟨w, hwT⟩).symm.trans hw))
    refine isCocartesianEdge_comp_of_eq F (he₃ ⟨w, hwT⟩ j) hc ((he₂ _ j).trans ha.symm) ?_ (h _ j)
    rw [he₁]
    exact SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)

omit hd [Q.Quasicategory] [X.Quasicategory] [S.Quasicategory] in
/-- The homotopy of `collageUnit` lifts to the collage over `Q`. -/
private theorem exists_homotopy {A : SSet.{u}} {k : A ⟶ nerve C} {t : A ⟶ Total d G}
    {i : Q ⟶ Total d G} (ht : t ≫ proj d G = k ≫ nerveMap (collageRight G))
    (hi : i ≫ proj d G = d ≫ nerveMap (collageLeft G)) (hi' : i ≫ retr d G = 𝟙 Q) :
    ∃ H : A ⊗ Δ[1] ⟶ Total d G, ι₀ ≫ H = (t ≫ retr d G) ≫ i ∧ ι₁ ≫ H = t ∧
      H ≫ retr d G = fst _ _ ≫ t ≫ retr d G ∧ ∀ x : A _⦋0⦌,
        ∃ h : d.app _ ((t ≫ retr d G).app _ x) = nerveVertex (G.obj ((k.app _ x).obj 0)),
          lift (SSet.const x) (𝟙 _) ≫ H = unitEdge h := by
  let H₀ : A ⊗ Δ[1] ⟶ nerve (Collage (arrowsTo G)) :=
    k ▷ Δ[1] ≫ nerveNatTransCylinder (collageUnit G)
  have htd : (t ≫ retr d G) ≫ d = k ≫ nerveMap G := by
    rw [comp_retr_comp, ht]
    rfl
  let H : A ⊗ Δ[1] ⟶ Total d G := pullback.lift H₀ (fst _ _ ≫ t ≫ retr d G) (by
    rw [Category.assoc, nerveNatTransCylinder_collageUnit_comp,
      CartesianMonoidalCategory.whiskerRight_fst_assoc,
      Category.assoc, htd]
    rfl)
  have H₁ : H ≫ proj d G = H₀ := pullback.lift_fst _ _ _
  have H₂ : H ≫ retr d G = fst _ _ ≫ t ≫ retr d G := pullback.lift_snd _ _ _
  have hu (x : A _⦋0⦌) : d.app _ ((t ≫ retr d G).app _ x) =
      nerveVertex (G.obj ((k.app _ x).obj 0)) :=
    (congrArg (fun k : A ⟶ nerve E ↦ k.app _ x) htd).trans (ComposableArrows.ext₀ rfl)
  refine ⟨H, pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_, H₂, fun x ↦ ⟨hu x, ?_⟩⟩
  · rw [Category.assoc, H₁, ι₀_comp_assoc, HigherToposTheory.ι₀_nerveNatTransCylinder,
      Category.assoc, hi, ← Category.assoc _ d, htd]
    rfl
  · rw [Category.assoc, H₂, Category.assoc, hi', Category.comp_id, ι₀_fst_assoc]
  · rw [Category.assoc, H₁, ι₁_comp_assoc, HigherToposTheory.ι₁_nerveNatTransCylinder, ht]
  · rw [Category.assoc, H₂, ι₁_fst_assoc]
  · apply pullback.hom_ext
    · rw [Category.assoc, H₁, unitEdge, pullback.lift_fst,
        CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
      exact congrArg SSet.yonedaEquiv.symm
        (HigherToposTheory.WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder
          (collageUnit G) (k.app _ x))
    · rw [Category.assoc, H₂, unitEdge, pullback.lift_snd, CartesianMonoidalCategory.lift_fst_assoc,
        SSet.const_comp]

end Collage

omit [SmallCategory E] in
/-- The maps that send given edges to coCartesian edges form a full simplicial subset that is closed
under equivalence. So its inclusion is a categorical fibration. -/
private theorem categoricalFibrations_mapsOverSubcomplex_ι [X.Quasicategory] [S.Quasicategory]
    [Q.Quasicategory] {q : X ⟶ Q} [InnerFibration q] {p : X ⟶ S} [InnerFibration p] {A : SSet.{u}}
    {a : A ⟶ Q} {W : ((Δ[1] : SSet.{u}) ⟶ A) → Prop} {P : (A ⟶ X) → Prop}
    (hP : ∀ F, F ≫ q = a → (P F ↔ ∀ e, W e → IsCocartesianEdge p (e ≫ F))) :
    categoricalFibrations (mapsOverSubcomplex a q P).ι := by
  have : InnerFibration (Over.mk q).hom := ‹InnerFibration q›
  have : (Over.mk q).left.Quasicategory := ‹X.Quasicategory›
  have : (overMappingSpace (Over.mk a) (Over.mk q)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have w (F) : (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk q) F).left ≫ q = a :=
    Over.w (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk q) F)
  let T : ObjectProperty (overMappingSpace (Over.mk a) (Over.mk q)).HomotopyCategory := fun F ↦
    P (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left
  have : T.IsClosedUnderIsomorphisms := ⟨fun {F F'} i hF ↦ by
    obtain ⟨H, -, hH⟩ := exists_homotopy_of_iso (F := HomotopyCategory.objEquiv F)
      (G := HomotopyCategory.objEquiv F') i
    exact (hP _ (w _)).2 fun e he ↦
      (isCocartesianEdge_comp_iff_of_homotopy H hH e).1 ((hP _ (w _)).1 hF e he)⟩
  exact HigherToposTheory.categoricalFibrations_fullSubcategory_ι T

/-- Restriction to the base change of `Q` along `G` is an equivalence on these sections. -/
private theorem categoricalEquivalences_restriction_of_isPullback [Q.Quasicategory]
    [X.Quasicategory] [S.Quasicategory] {d : Q ⟶ nerve E} (hd : IsCocartesianFibration d)
    {q : X ⟶ Q} (hq : categoricalFibrations q) {v : Q ⟶ S} [InnerFibration (q ≫ v)] {G : C ⥤ E}
    {A : SSet.{u}} {k : A ⟶ nerve C} {s : A ⟶ Q} (sq : IsPullback k s (nerveMap G) d)
    {J : E → Type u} {c : ∀ x, J x → C} (f : ∀ x j, x ⟶ G.obj (c x j))
    (hf : ∀ (x : E) (b : C) (g : x ⟶ G.obj b), ∃! y : Σ j, (c x j ⟶ b), f x y.1 ≫ G.map y.2 = g)
    (hG : ∀ b : C, ∃ (j : J (G.obj b)) (g : c _ j ⟶ b), IsIso g ∧ f _ j ≫ G.map g = 𝟙 _)
    (hlim : ∀ (x : E) (k : simplicialLeftCone (nerve (Discrete (J x))) ⟶ X),
      (∀ j, ((discreteConeLeg j ≫ k) ≫ q) ≫ d = nerveEdge (f x j)) →
      (∀ j, IsCocartesianEdge d ((discreteConeLeg j ≫ k) ≫ q)) →
      (∀ j, IsCocartesianEdge (q ≫ v) (discreteConeLeg j ≫ k)) → IsRelativeLimitDiagram q k)
    (hex : ∀ (x : E) (y : Q _⦋0⦌) (e : J x → ((Δ[1] : SSet.{u}) ⟶ Q)) (z : J x → X _⦋0⦌),
      (∀ j, stdSimplex.δ 1 ≫ e j = SSet.const y ∧ e j ≫ d = nerveEdge (f x j) ∧
        IsCocartesianEdge d (e j) ∧ SSet.const (z j) ≫ q = stdSimplex.δ 0 ≫ e j) →
      ∃ (w : X _⦋0⦌) (g : J x → ((Δ[1] : SSet.{u}) ⟶ X)), q.app (op ⦋0⦌) w = y ∧
        ∀ j, stdSimplex.δ 1 ≫ g j = SSet.const w ∧ stdSimplex.δ 0 ≫ g j = SSet.const (z j) ∧
          g j ≫ q = e j ∧ IsCocartesianEdge (q ≫ v) (g j))
    {P : (Q ⟶ X) → Prop} (hP : ∀ F, F ≫ q = 𝟙 _ → (P F ↔ ∀ x j (e : (Δ[1] : SSet.{u}) ⟶ Q),
      e ≫ d = nerveEdge (f x j) → IsCocartesianEdge d e → IsCocartesianEdge (q ≫ v) (e ≫ F)))
    {θ : (mapsOverSubcomplex (𝟙 _) q P : SSet.{u}) ⟶ overMappingSpace (Over.mk s) (Over.mk q)}
    (hθ : θ ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint s) =
      mapsOverInclusion (𝟙 _) q P ≫ (pre s).app X) : categoricalEquivalences θ := by
  have := innerFibration_base hd
  have := innerFibration_base (isCocartesianFibration_proj G hd)
  have : (Total d G).Quasicategory := quasicategory_of_innerFibration (proj d G)
  have : InnerFibration q := ((quasicategoryIsofibrations_iff q).1
    (categoricalFibrations_le_quasicategoryIsofibrations q hq)).1
  let i : Q ⟶ Total d G := pullback.lift (d ≫ nerveMap (collageLeft G)) (𝟙 Q)
    (by rw [Category.id_comp]; rfl)
  obtain ⟨t, ht, rfl⟩ : ∃ t : A ⟶ Total d G, t ≫ proj d G = k ≫ nerveMap (collageRight G) ∧
      t ≫ retr d G = s :=
    ⟨pullback.lift (k ≫ nerveMap (collageRight G)) s sq.w, pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
  have hi : i ≫ proj d G = d ≫ nerveMap (collageLeft G) := pullback.lift_fst _ _ _
  have hi' : i ≫ retr d G = 𝟙 Q := pullback.lift_snd _ _ _
  obtain ⟨H, h₀, h₁, hH, hu⟩ := exists_homotopy ht hi hi'
  obtain ⟨I, e, he, hQ⟩ := exists_computesRightKanExtensions hd f hf hlim hex
  obtain ⟨κ, hκ⟩ := exists_iso_fullSubcategory sq ht rfl
  obtain ⟨R, hR, hR'⟩ := he.exists_trivialKanFibrations hq fun F _ ↦ (hQ F).symm
  obtain ⟨c', hc'⟩ := exists_overMappingSpace_iso (p := q) κ (a := t ≫ retr d G)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ retr d G) hκ))
  have hunit (F : Total d G ⟶ X) (hF : F ≫ q = retr d G)
      (hF' : ∀ x j (a : (Δ[1] : SSet.{u}) ⟶ Total d G),
        a ≫ proj d G = nerveEdge (collageArrow G (f x j)) →
        IsCocartesianEdge (proj d G) a → IsCocartesianEdge (q ≫ v) (a ≫ F)) {b : C} {y : Q _⦋0⦌}
      (h : d.app (op ⦋0⦌) y = nerveVertex (G.obj b)) :
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (unitEdge h ≫ F)))) := by
    obtain ⟨j, g, hg, w⟩ := hG b
    exact isIso_homMk_unitEdge hd (by rw [← Category.assoc, hF]) w (hF' _ j) h
  refine categoricalEquivalences_restriction_of_retract (i := i) hi' h₀ h₁ hH
    (fun F hF hF' x j a ha hc ↦ ?_) (fun F hF hF' ↦ ?_) (fun F hF hF' x ↦ ?_)
    (R := R ≫ c'.hom) ?_ (categoricalEquivalences.comp_mem _ _ ?_
      (MorphismProperty.of_isIso _ _)) hθ
  · rw [← Category.assoc]
    refine (hP F hF).1 hF' x j _ ?_ ((isCocartesianEdge_proj_iff G hd _).1 hc)
    rw [comp_retr_comp, ha, arrow_comp_retraction]
  · refine (hP _ ((Category.assoc _ _ _).trans ((congrArg (i ≫ ·) hF).trans hi'))).2
      fun x j a ha hc ↦ isCocartesianEdge_left_comp hd hi hi' (hF' x j)
        (fun y h ↦ hunit F hF hF' h) ha hc
  · obtain ⟨h, hx⟩ := hu x
    rw [← Category.assoc, hx]
    exact hunit F hF hF' h
  · refine (Category.assoc _ _ _).trans ((congrArg (R ≫ ·) hc').trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hR).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
    exact (NatTrans.congr_app (pre_map κ.hom _) X).symm.trans
      (congrArg (fun l ↦ (pre l).app X) hκ)
  · rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hR'
    exact categoricalEquivalence_of_rlp_monomorphisms hR'

/-- Let `d : Q ⟶ N(E)` be a coCartesian fibration, `q : X ⟶ Q` a categorical fibration, and `v` a
map from `Q` to a quasicategory `S`. Let `f x j : x ⟶ G (c x j)` be arrows of `E` such that every
arrow `x ⟶ G b` factors in exactly one way through exactly one of them, and such that for every `b`
one of the arrows from `G b` is the identity of `G b` up to an isomorphism of `C`. Consider the
edges of `X` over coCartesian lifts of the arrows `f x j` that are coCartesian over `S`. Suppose
that every cone of such edges is a limit relative to `q` and that such cones exist for all families
of targets.

Let `P` be the class of the sections of `q` that send all coCartesian lifts of the arrows `f x j` to
edges that are coCartesian over `S`. Let `r : K ⟶ A` be a categorical equivalence to the base change
`A` of `Q` along `G` such that the composite `K ⟶ Q` is a monomorphism. Then restriction to `K` is a
trivial Kan fibration on the sections in `P`. -/
theorem exists_trivialKanFibrations_restriction_of_isPullback [Q.Quasicategory]
    [X.Quasicategory] [S.Quasicategory] {d : Q ⟶ nerve E} (hd : IsCocartesianFibration d)
    {q : X ⟶ Q} (hq : categoricalFibrations q) {v : Q ⟶ S} [InnerFibration (q ≫ v)] {G : C ⥤ E}
    {A : SSet.{u}} {k : A ⟶ nerve C} {s : A ⟶ Q} (sq : IsPullback k s (nerveMap G) d)
    {J : E → Type u} {c : ∀ x, J x → C} (f : ∀ x j, x ⟶ G.obj (c x j))
    (hf : ∀ (x : E) (b : C) (g : x ⟶ G.obj b), ∃! y : Σ j, (c x j ⟶ b), f x y.1 ≫ G.map y.2 = g)
    (hG : ∀ b : C, ∃ (j : J (G.obj b)) (g : c _ j ⟶ b), IsIso g ∧ f _ j ≫ G.map g = 𝟙 _)
    (hlim : ∀ (x : E) (k : simplicialLeftCone (nerve (Discrete (J x))) ⟶ X),
      (∀ j, ((discreteConeLeg j ≫ k) ≫ q) ≫ d = nerveEdge (f x j)) →
      (∀ j, IsCocartesianEdge d ((discreteConeLeg j ≫ k) ≫ q)) →
      (∀ j, IsCocartesianEdge (q ≫ v) (discreteConeLeg j ≫ k)) → IsRelativeLimitDiagram q k)
    (hex : ∀ (x : E) (y : Q _⦋0⦌) (e : J x → ((Δ[1] : SSet.{u}) ⟶ Q)) (z : J x → X _⦋0⦌),
      (∀ j, stdSimplex.δ 1 ≫ e j = SSet.const y ∧ e j ≫ d = nerveEdge (f x j) ∧
        IsCocartesianEdge d (e j) ∧ SSet.const (z j) ≫ q = stdSimplex.δ 0 ≫ e j) →
      ∃ (w : X _⦋0⦌) (g : J x → ((Δ[1] : SSet.{u}) ⟶ X)), q.app (op ⦋0⦌) w = y ∧
        ∀ j, stdSimplex.δ 1 ≫ g j = SSet.const w ∧ stdSimplex.δ 0 ≫ g j = SSet.const (z j) ∧
          g j ≫ q = e j ∧ IsCocartesianEdge (q ≫ v) (g j))
    {P : (Q ⟶ X) → Prop} (hP : ∀ F, F ≫ q = 𝟙 _ → (P F ↔ ∀ x j (e : (Δ[1] : SSet.{u}) ⟶ Q),
      e ≫ d = nerveEdge (f x j) → IsCocartesianEdge d e → IsCocartesianEdge (q ≫ v) (e ≫ F)))
    {K : SSet.{u}} (r : K ⟶ A) (hr : categoricalEquivalences r) [Mono (r ≫ s)] {g : K ⟶ Q}
    (hg : r ≫ s = g) :
    ∃ R : (mapsOverSubcomplex (𝟙 _) q P : SSet.{u}) ⟶ overMappingSpace (Over.mk g) (Over.mk q),
      R ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint g) =
        mapsOverInclusion (𝟙 _) q P ≫ (pre g).app X ∧ trivialKanFibrations R := by
  subst hg
  have : InnerFibration q := ((quasicategoryIsofibrations_iff q).1
    (categoricalFibrations_le_quasicategoryIsofibrations q hq)).1
  let ι := (mapsOverSubcomplex (𝟙 _) q P).ι
  let θ := ι ≫ sectionSpaceRestrictTo q s (Category.comp_id s)
  have hθ : θ ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint s) =
      mapsOverInclusion (𝟙 _) q P ≫ (pre s).app X := by
    refine (Category.assoc _ _ _).trans ((congrArg (ι ≫ ·)
      (HigherToposTheory.sectionSpaceRestrictTo_fst _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm
  let R := ι ≫ sectionSpaceRestrictTo q (r ≫ s) (Category.comp_id _)
  have hR : R = θ ≫ sectionSpaceRestrictTo q r rfl := by
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [HigherToposTheory.sectionSpaceRestrictTo_comp]
  refine ⟨R, ?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (ι ≫ ·)
      (HigherToposTheory.sectionSpaceRestrictTo_fst _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm
  · rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms,
      ← categoricalFibrations_inf_categoricalEquivalences]
    refine ⟨categoricalFibrations.comp_mem _ _ ?_ ?_, ?_⟩
    · exact categoricalFibrations_mapsOverSubcomplex_ι (p := q ≫ v)
        (W := fun e ↦ ∃ x j, e ≫ d = nerveEdge (f x j) ∧ IsCocartesianEdge d e)
        fun F hF ↦ (hP F hF).trans ⟨fun h e ⟨x, j, he, hc⟩ ↦ h x j e he hc,
          fun h x j e he hc ↦ h e ⟨x, j, he, hc⟩⟩
    · rw [HigherToposTheory.sectionSpaceRestrictTo_eq]
      exact categoricalFibrations.comp_mem _ _
        (HigherToposTheory.categoricalFibrations_sectionSpaceRestriction hq _)
        (MorphismProperty.of_isIso _ _)
    · rw [hR]
      exact categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_restriction_of_isPullback hd hq sq f hf hG hlim hex hP hθ)
        (isCategoricalEquivalence_sectionSpaceRestrictTo hq _
          (.of_categoricalEquivalences _ hr)).categoricalEquivalences

end HigherAlgebra.Quasicategory
