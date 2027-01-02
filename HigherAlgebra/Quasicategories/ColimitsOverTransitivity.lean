module

public import HigherAlgebra.Quasicategories.LiftMappingSpacesKan
public import HigherAlgebra.Quasicategories.RelativeLinks
import HigherAlgebra.Quasicategories.JoinCylinder
import HigherToposTheory.Chapter4.FiberwiseKanExtensionCriterion
import HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Transitivity for colimits over the cones of a fixed ∞-category

Let `U₀ ⊆ U₁ ⊆ U` be full subcategories and let `h : U ⟶ C` be a map to an ∞-category over `O`.
Suppose that `h` is given at the objects outside of `U₀` by colimits over the relative slices of
`U₀`, for the cones which occur in `U`. Then `h` is also given at each object by a colimit over the
relative slice of `U₁`.

More generally, let `P` be a property of objects of `U` which holds for the source of each map to an
object with this property. Then the statement is true if we consider only the cones whose cone point
does not have the property `P`. For the proof we replace `C` by a smaller ∞-category over `U`. Over
the objects with the property `P` it contains only the values of `h`, so that the condition is
satisfied for all cones.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.PointwiseKanExtension hiding IsRelativeColimitDiagram
open HigherAlgebra.RelativeSlices
open LeanFormalizations.Quasicategories (stdSimplex_hom_ext_on_vertices)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

/-- The inclusion of a full subcategory is full on vertices. -/
private theorem isFullOnVertices_fullSubcategory {B : SSet.{u}}
    (P : ObjectProperty B.HomotopyCategory) :
    IsFullOnVertices (fullSubcategory B P).ι :=
  isFullOnVertices_of_exists_lift fun _ s hs ↦ ⟨Subcomplex.lift s
    (range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
      obtain ⟨y, hy⟩ := hs v
      rw [← hy]
      exact (mem_fullSubcategory_obj_zero _ _).1 y.2), Subcomplex.lift_ι _ _⟩

private theorem isRelativeColimitDiagram_of_isIso {K K' D E : SSet.{u}} [D.Quasicategory]
    [E.Quasicategory] (p : D ⟶ E) [InnerFibration p] (j : K ⟶ K') [IsIso j]
    {c : simplicialJoin K' (Δ[0] : SSet.{u}) ⟶ D} {c' : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D}
    (hj : ⋆[j, 𝟙 (Δ[0] : SSet.{u})] ≫ c = c')
    (h : PointwiseKanExtension.IsRelativeColimitDiagram p c) :
    PointwiseKanExtension.IsRelativeColimitDiagram p c' := by
  subst hj
  exact (isRelativeColimitDiagram_iff_relativeColimits _ _).2
    ((trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal p
      (isCofinal_of_isIso j) c).1 ((isRelativeColimitDiagram_iff_relativeColimits _ _).1 h))

/-- A relative left Kan extension from a full subcategory restricts to a relative left Kan
extension on each larger full subcategory. -/
private theorem isPointwiseRelativeLeftKanExtension_restrict {B D E : SSet.{u}} [B.Quasicategory]
    [D.Quasicategory] [E.Quasicategory] {P₀ P₁ : ObjectProperty B.HomotopyCategory} (h : P₀ ≤ P₁)
    (F : B ⟶ D) (p : D ⟶ E) [InnerFibration p] (G : B ⟶ E)
    (hF : IsPointwiseRelativeLeftKanExtension P₀ ((fullSubcategory B P₀).ι ≫ F) p G F) :
    IsPointwiseRelativeLeftKanExtension
      (P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B P₁).ι))
      ((fullSubcategory (fullSubcategory B P₁ : SSet.{u}) _).ι ≫ (fullSubcategory B P₁).ι ≫ F) p
      ((fullSubcategory B P₁).ι ≫ G) ((fullSubcategory B P₁).ι ≫ F) := by
  let i₁ := (fullSubcategory B P₁).ι
  let Q := P₀.inverseImage (SSet.mapHomotopyCategory i₁)
  let i := (fullSubcategory (fullSubcategory B P₁ : SSet.{u}) Q).ι
  refine ⟨rfl, by rw [Category.assoc, hF.base_eq], fun x ↦ ?_⟩
  have hr : Subcomplex.range (i ≫ i₁) ≤ fullSubcategory B P₀ :=
    range_le_fullSubcategory_of_vertices _ _ fun v ↦ (mem_fullSubcategory_obj_zero Q _).1 v.2
  have hr₁ : Subcomplex.range (fullSubcategory B P₀).ι ≤ fullSubcategory B P₁ :=
    range_le_fullSubcategory_of_vertices _ _ fun v ↦
      h _ ((mem_fullSubcategory_obj_zero P₀ _).1 v.2)
  have hr₂ : Subcomplex.range (Subcomplex.lift (fullSubcategory B P₀).ι hr₁) ≤
      fullSubcategory (fullSubcategory B P₁ : SSet.{u}) Q :=
    range_le_fullSubcategory_of_vertices Q _ fun v ↦ (mem_fullSubcategory_obj_zero P₀ _).1 v.2
  let g := Subcomplex.lift (i ≫ i₁) hr
  have hg : g ≫ (fullSubcategory B P₀).ι = i ≫ i₁ := Subcomplex.lift_ι _ _
  have : IsIso g := by
    refine ⟨Subcomplex.lift _ hr₂, ?_, ?_⟩
    · rw [← cancel_mono i, ← cancel_mono i₁]
      rfl
    · rw [← cancel_mono (fullSubcategory B P₀).ι]
      rfl
  have hfull : IsFullOnVertices i₁ := isFullOnVertices_fullSubcategory P₁
  have hσ : (yonedaEquiv.symm x : Δ[0] ⟶ _) ≫ i₁ = yonedaEquiv.symm (i₁.app _ x) :=
    yonedaEquiv_symm_comp _ _
  let j := linkPostcomp hg.symm hσ
  have : IsIso j := isIso_linkPostcomp i₁ hfull g hg.symm hσ
  have hj : ⋆[j, 𝟙 (Δ[0] : SSet.{u})] ≫ inducedCommaCone P₀ F (i₁.app _ x) =
      inducedCommaCone Q (i₁ ≫ F) x := by
    rw [inducedCommaCone, inducedCommaCone, linkPostcomp_evaluation_assoc]
  exact isRelativeColimitDiagram_of_isIso p j hj (hF.pointwise (i₁.app _ x))

variable {C O U U₀ U₁ : SSet.{u}} {q : C ⟶ O} {h : U ⟶ C}

/-- If `h` is given at the objects outside of `U₀` by colimits over the relative slices of `U₀`, for
all cones in `U`, then it is given at each object by a colimit over the relative slice of a larger
full subcategory `U₁`. -/
private theorem isColimitOverCone_linkEvaluation_of_forall [U.Quasicategory] [O.Quasicategory]
    (hq : categoricalFibrations q) (i₀ : U₀ ⟶ U) [Mono i₀] (hi₀ : IsFullOnVertices i₀)
    (i₁ : U₁ ⟶ U) [Mono i₁] (hi₁ : IsFullOnVertices i₁) (a : U₀ ⟶ U₁) (ha : a ≫ i₁ = i₀)
    (H : ∀ x : U _⦋0⦌, x ∉ Set.range (i₀.app (op ⦋0⦌)) →
      ∀ e : simplicialJoin (simplicialJoin (relativeLink i₀ (SSet.yonedaEquiv.symm x)) Δ[0])
          (Δ[0] : SSet.{u}) ⟶ U,
        simplicialJoinInl _ _ ≫ e = linkEvaluation i₀ (SSet.yonedaEquiv.symm x) →
          IsColimitOverCone q (linkEvaluation i₀ (SSet.yonedaEquiv.symm x) ≫ h) (e ≫ h ≫ q))
    (x : U _⦋0⦌)
    (e : simplicialJoin (simplicialJoin (relativeLink i₁ (SSet.yonedaEquiv.symm x)) Δ[0])
      (Δ[0] : SSet.{u}) ⟶ U)
    (he : simplicialJoinInl _ _ ≫ e = linkEvaluation i₁ (SSet.yonedaEquiv.symm x)) :
    IsColimitOverCone q (linkEvaluation i₁ (SSet.yonedaEquiv.symm x) ≫ h) (e ≫ h ≫ q) := by
  have hp : categoricalFibrations (pullback.snd q (h ≫ q)) :=
    MorphismProperty.pullback_snd _ _ hq
  have := ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1 hp).1
  have := ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1 hq).1
  have : (pullback q (h ≫ q)).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  have hP : rangeVertexProperty i₀ ≤ rangeVertexProperty i₁ := by
    rintro y ⟨z, hz⟩
    exact ⟨a.app _ z, (congrArg (fun t ↦ t.app (op ⦋0⦌) z) ha).trans hz⟩
  have h₀ := isPointwiseRelativeLeftKanExtension_of_isColimitOverCone (h := h) hq
    (rangeVertexProperty i₀) fun x hx ↦ isColimitOverCone_fullSubcategory hq i₀ hi₀ x (H x hx)
  have h₁ := (isPointwiseRelativeLeftKanExtension_iff_of_middleExtension hP _ _ _
    (isPointwiseRelativeLeftKanExtension_restrict hP _ _ _ h₀)).2 h₀
  let j := FiberwiseKanMap.sourceLinkIso (fullOnVerticesIso i₁ hi₁) (fullOnVerticesIso_hom_ι i₁ hi₁)
    (SSet.yonedaEquiv.symm x)
  have hj' := FiberwiseKanMap.sourceLinkIso_evaluation _ (fullOnVerticesIso_hom_ι i₁ hi₁)
    (SSet.yonedaEquiv.symm x)
  have h₂ := (isRelativeColimitDiagram_iff_relativeColimits _ _).1 (h₁.pointwise x)
  have h₃ : IsRelativeColimitDiagram (pullback.snd q (h ≫ q))
      (linkEvaluation i₁ (SSet.yonedaEquiv.symm x) ≫ liftSection q h rfl) := by
    rw [← hj', Category.assoc]
    exact (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal _
      (isCofinal_of_isIso j.hom) _).1 h₂
  have h₄ := isColimitOverCone_of_isPullback_of_isColimitOverCone
    (IsPullback.of_hasPullback q (h ≫ q))
    (e := e) (by rw [Category.assoc, pullback.lift_snd, Category.comp_id, he])
    (isColimitOverCone_of_isRelativeColimitDiagram h₃ e)
  rwa [Category.assoc, pullback.lift_fst] at h₄

section Rigid

variable {U E T X Y : SSet.{u}} {π : E ⟶ U} {s : U ⟶ E}

/-- The simplices of `E` whose faces over `N` are given by the section `s`. -/
private def rigid (π : E ⟶ U) (s : U ⟶ E) (N : U.Subcomplex) : E.Subcomplex where
  obj n := {x | ∀ ⦃m⦄ (f : n ⟶ m), π.app m (E.map f x) ∈ N.obj m →
    s.app m (π.app m (E.map f x)) = E.map f x}
  map g x hx m f h := by
    have e : E.map f (E.map g x) = E.map (g ≫ f) x := by simp
    rw [e] at h ⊢
    exact hx _ h

variable {N : U.Subcomplex}

private theorem exists_lift_rigid {t : T ⟶ E} (ht : ∀ n (z : T.obj n),
    (t ≫ π).app n z ∈ N.obj n → (t ≫ π ≫ s).app n z = t.app n z) :
    ∃ t', t' ≫ (rigid π s N).ι = t := by
  refine ⟨Subcomplex.lift t ?_, Subcomplex.lift_ι _ _⟩
  rintro n _ ⟨z, rfl⟩ m f h
  have e := (NatTrans.naturality_apply t f z).symm
  exact (congrArg (fun x ↦ s.app m (π.app m x)) e).trans
    ((ht m (T.map f z) ((congrArg (fun x ↦ π.app m x ∈ N.obj m) e).mp h)).trans e.symm)

private theorem rigid_app (t : T ⟶ (rigid π s N : SSet.{u})) {n} (z : T.obj n)
    (h : (t ≫ (rigid π s N).ι ≫ π).app n z ∈ N.obj n) :
    (t ≫ (rigid π s N).ι ≫ π ≫ s).app n z = (t ≫ (rigid π s N).ι).app n z := by
  have h' := (t.app n z).2 (𝟙 n)
  have e : E.map (𝟙 n) (t.app n z).1 = (t.app n z).1 := by simp
  rw [e] at h'
  exact h' h

private theorem rigid_comp (t : T ⟶ (rigid π s N : SSet.{u}))
    (h : Subcomplex.range (t ≫ (rigid π s N).ι ≫ π) ≤ N) :
    t ≫ (rigid π s N).ι ≫ π ≫ s = t ≫ (rigid π s N).ι :=
  SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ rigid_app t z (h n ⟨z, rfl⟩)

private theorem hasLiftingProperty_rigid (hs : s ≫ π = 𝟙 U) (j : X ⟶ Y)
    (hj : HasLiftingProperty j π) (H : ∀ c : Y ⟶ U, Subcomplex.range c ≤ N ∨
      ∀ n (y : Y.obj n), c.app n y ∈ N.obj n → ∃ x, j.app n x = y) :
    HasLiftingProperty j ((rigid π s N).ι ≫ π) where
  sq_hasLift {a c} sq := by
    have hw : a ≫ (rigid π s N).ι ≫ π = j ≫ c := sq.w
    suffices ∃ l : Y ⟶ (rigid π s N : SSet.{u}), j ≫ l ≫ (rigid π s N).ι = a ≫ (rigid π s N).ι ∧
        l ≫ (rigid π s N).ι ≫ π = c by
      obtain ⟨l, h₁, h₂⟩ := this
      exact ⟨⟨l, by rw [← cancel_mono (rigid π s N).ι, Category.assoc, h₁], h₂⟩⟩
    obtain hc | hc := H c
    · obtain ⟨l, hl⟩ := exists_lift_rigid (π := π) (s := s) (N := N) (t := c ≫ s) fun n z _ ↦ by
        rw [Category.assoc, reassoc_of% hs]
      refine ⟨l, ?_, by rw [reassoc_of% hl, hs, Category.comp_id]⟩
      rw [hl, ← rigid_comp a (by
        rw [hw]
        rintro n _ ⟨z, rfl⟩
        exact hc n ⟨j.app n z, rfl⟩), reassoc_of% hw]
    · obtain ⟨⟨l⟩⟩ := hj.sq_hasLift ⟨(Category.assoc _ _ _).trans hw⟩
      obtain ⟨l', hl'⟩ := exists_lift_rigid (π := π) (s := s) (N := N) (t := l.l) fun n z hz ↦ by
        rw [l.fac_right] at hz
        obtain ⟨x, rfl⟩ := hc n z hz
        have e := congrArg (fun t ↦ t.app n x) l.fac_left
        have h := rigid_app a x (by rw [hw]; exact hz)
        exact (congrArg (fun z ↦ s.app n (π.app n z)) e).trans (h.trans e.symm)
      exact ⟨l', by rw [hl', l.fac_left], by rw [reassoc_of% hl', l.fac_right]⟩

variable {P : ObjectProperty U.HomotopyCategory}

/-- The full subcategory of the objects with the property `P` contains the source of each map to
one of its objects. -/
private def IsSieve (P : ObjectProperty U.HomotopyCategory) : Prop :=
  ∀ ε : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ U,
    P (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr Δ[0] Δ[0] ≫ ε))) →
      P (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl Δ[0] Δ[0] ≫ ε)))

private theorem IsSieve.of_edge (hP : IsSieve P) {x y : U _⦋0⦌} (ε : SSet.Edge x y)
    (hy : P (HomotopyCategory.mk y)) : P (HomotopyCategory.mk x) := by
  let J := (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom
  let ε' := SSet.yonedaEquiv.symm ε.edge
  have h₀ : simplicialJoinInl Δ[0] Δ[0] ≫ J ≫ ε' = stdSimplex.δ 1 ≫ ε' :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ε')
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl)
  have h₁ : simplicialJoinInr Δ[0] Δ[0] ≫ J ≫ ε' = stdSimplex.δ 0 ≫ ε' :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ε')
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr)
  have h := hP (J ≫ ε')
  rw [h₀, h₁, stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, ε.src_eq, ε.tgt_eq] at h
  exact h hy

private theorem vertex_mem {c : T ⟶ U} {n : ℕ} {x : T _⦋n⦌}
    (hx : c.app _ x ∈ (fullSubcategory U P).obj (op ⦋n⦌)) (v : ⦋0⦌ ⟶ ⦋n⦌) :
    P (HomotopyCategory.mk (c.app _ (T.map v.op x))) := by
  rw [NatTrans.naturality_apply]
  exact hx v

/-- The smaller ∞-category is a categorical fibration over `U`. -/
private theorem categoricalFibrations_rigid [U.Quasicategory] (hs : s ≫ π = 𝟙 U) (hP : IsSieve P)
    (hπ : categoricalFibrations π) :
    categoricalFibrations ((rigid π s (fullSubcategory U P)).ι ≫ π) := by
  obtain ⟨h₁, h₂⟩ := (quasicategoryIsofibrations_iff π).1
    ((categoricalFibrations_iff_quasicategoryIsofibrations π).1 hπ)
  refine (categoricalFibrations_iff_quasicategoryIsofibrations _).2
    ((quasicategoryIsofibrations_iff _).2 ⟨⟨?_⟩, hasLiftingProperty_rigid hs _ h₂ fun c ↦ ?_⟩)
  · intro X Y j hj
    have h := mem_innerFibrations π _ hj
    obtain @⟨n, k, hk, hn⟩ := hj
    refine hasLiftingProperty_rigid hs _ h fun c ↦ ?_
    by_cases hc : P (HomotopyCategory.mk (c.app _ (stdSimplex.obj₀Equiv.symm (Fin.last _))))
    · refine Or.inl (range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_)
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      let ε : SSet.Edge (X := Δ[n + 2]) (stdSimplex.obj₀Equiv.symm i)
          (stdSimplex.obj₀Equiv.symm (Fin.last _)) :=
        { edge := stdSimplex.edge _ i _ (Fin.le_last i)
          src_eq := stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl
          tgt_eq := stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl }
      exact hP.of_edge (ε.map c) hc
    · refine Or.inr fun ⟨⟨d⟩⟩ x hx ↦ ⟨⟨x, (mem_horn_iff _ _).2 fun h ↦ hc ?_⟩, rfl⟩
      obtain ⟨z, hz⟩ | hz := (Set.ext_iff.1 h (Fin.last _)).2 (Set.mem_univ _)
      · refine (congrArg (fun t ↦ P (HomotopyCategory.mk (c.app _ t))) ?_).mp
          (vertex_mem hx (SimplexCategory.const ⦋0⦌ ⦋d⦌ z))
        ext t
        fin_cases t
        exact congrArg Fin.val hz
      · exact absurd hz.symm hn.ne
  · by_cases hc : P (HomotopyCategory.mk (c.app _ coherentIso.x₀))
    · refine Or.inl (range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_)
      obtain ⟨⟨_ | _⟩, rfl⟩ := ComposableArrows.mk₀_surjective v
      · exact hc
      · exact hP.of_edge (coherentIso.inv.map c) hc
    · refine Or.inr fun ⟨⟨n⟩⟩ x hx ↦ (hc ?_).elim
      have h := vertex_mem hx (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
      obtain ⟨⟨_ | _⟩, hv⟩ := ComposableArrows.mk₀_surjective
        (coherentIso.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x) <;> rw [hv] at h
      · exact h
      · exact hP.of_edge (coherentIso.hom.map c) h

variable {K : SSet.{u}} {c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ U}
  {e : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ U}

private theorem isConeFamily_comp {C D O K T : SSet.{u}} (i : D ⟶ C) [Mono i] {q : C ⟶ O}
    {p : K ⟶ D} {e : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ O} {v : simplicialJoin K T ⟶ D} :
    IsConeFamily q (p ≫ i) e T (v ≫ i) ↔ IsConeFamily (i ≫ q) p e T v := by
  unfold IsConeFamily
  rw [← Category.assoc, cancel_mono, Category.assoc]

private theorem app_point {X : SSet.{u}} (f : (Δ[0] : SSet.{u}) ⟶ X) (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    f.app (op ⦋0⦌) v = SSet.yonedaEquiv f := by
  have hv : v = SSet.yonedaEquiv (𝟙 _) :=
    SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [hv, ← SSet.yonedaEquiv_comp, Category.id_comp]

/-- A family of cones with cone point outside of `P` belongs to the smaller ∞-category if its
base is given by the section. -/
private theorem exists_lift_of_isConeFamily (hs : s ≫ π = 𝟙 U) {d : X ⟶ U}
    {e : simplicialJoin X (Δ[0] : SSet.{u}) ⟶ U}
    (hP : ¬ P (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr X Δ[0] ≫ e))))
    {v : simplicialJoin X T ⟶ E} (hv : IsConeFamily π (d ≫ s) e T v) :
    ∃ v', v' ≫ (rigid π s (fullSubcategory U P)).ι = v := by
  refine exists_lift_rigid fun ⟨⟨n⟩⟩ z hz ↦ ?_
  obtain ⟨b, hb⟩ : ∃ b, b ≫ simplicialJoinInl X T = SSet.yonedaEquiv.symm z := by
    refine exists_of_color_zero _ (stdSimplex_hom_ext_on_vertices fun t ↦ ?_)
    obtain ⟨x, hx⟩ | ⟨y, hy⟩ := simplicialJoin_vertex_mem_range _ _
      ((SSet.yonedaEquiv.symm z).app _ t)
    · exact (congrArg ((joinColor X T).app _) hx.symm).trans
        ((congrArg (fun t ↦ t.app (op ⦋0⦌) x) (inl_color X T)).trans (by rfl))
    · refine (hP ?_).elim
      have h : simplicialJoinInr X T ≫ v ≫ π =
          stdSimplex.isTerminalObj₀.from T ≫ simplicialJoinInr _ _ ≫ e := by
        rw [hv.2, reassoc_of% simplicialJoinInr_naturality]
      have h' := (congrArg (fun t ↦ t.app (op ⦋0⦌) y) h).trans
        (app_point (simplicialJoinInr _ _ ≫ e) _)
      rw [← h']
      exact (congrArg (fun t ↦ P (HomotopyCategory.mk ((v ≫ π).app _ t))) hy).mpr
        (vertex_mem hz (stdSimplex.objEquiv t))
  have hz' : z = (simplicialJoinInl X T).app _ (SSet.yonedaEquiv b) := by
    rw [← SSet.yonedaEquiv_comp, hb, Equiv.apply_symm_apply]
  have h : simplicialJoinInl X T ≫ v ≫ π ≫ s = simplicialJoinInl X T ≫ v := by
    rw [reassoc_of% hv.1, hv.1, reassoc_of% hs]
  rw [hz']
  exact congrArg (fun t ↦ t.app _ (SSet.yonedaEquiv b)) h

/-- For cones with cone point outside of `P`, the condition on colimits is the same for the smaller
∞-category. -/
private theorem isColimitOverCone_rigid_iff (hs : s ≫ π = 𝟙 U)
    (hP : ¬ P (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ e))))
    {s' : U ⟶ (rigid π s (fullSubcategory U P) : SSet.{u})} (hs' : s' ≫ (rigid π s _).ι = s) :
    IsColimitOverCone ((rigid π s (fullSubcategory U P)).ι ≫ π) (c ≫ s') e ↔
      IsColimitOverCone π (c ≫ s) e := by
  have hs₂ : s' ≫ (rigid π s (fullSubcategory U P)).ι ≫ π = 𝟙 U := by rw [reassoc_of% hs', hs]
  have hP' : ¬ P (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫
      ⋆[simplicialJoinInl K Δ[0], 𝟙 (Δ[0] : SSet.{u})] ≫ e))) := by
    rwa [reassoc_of% simplicialJoinInr_naturality, Category.id_comp]
  have hc {X T : SSet.{u}} (d : X ⟶ U) (e : simplicialJoin X (Δ[0] : SSet.{u}) ⟶ U)
      (v : simplicialJoin X T ⟶ (rigid π s (fullSubcategory U P) : SSet.{u})) :
      IsConeFamily π (d ≫ s) e T (v ≫ (rigid π s _).ι) ↔
        IsConeFamily ((rigid π s (fullSubcategory U P)).ι ≫ π) (d ≫ s') e T v := by
    rw [← isConeFamily_comp, Category.assoc, hs']
  unfold IsColimitOverCone
  simp only [← Category.assoc (simplicialJoinInl K Δ[0]) c]
  refine forall_congr' fun n ↦ ⟨fun H a b ha hb hab ↦ ?_, fun H a b ha hb hab ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := exists_lift_of_isConeFamily hs hP ha
    obtain ⟨b, rfl⟩ := exists_lift_of_isConeFamily hs hP' hb
    obtain ⟨f, hf, rfl, rfl⟩ := H a b ((hc _ _ _).1 ha) ((hc _ _ _).1 hb) (by
      rwa [← cancel_mono (rigid π s (fullSubcategory U P)).ι, Category.assoc, Category.assoc])
    exact ⟨f ≫ (rigid π s _).ι, (hc _ _ _).2 hf, (Category.assoc _ _ _).symm,
      (Category.assoc _ _ _).symm⟩
  · obtain ⟨f, hf, h₁, h₂⟩ := H _ _ ((hc _ _ _).2 ha) ((hc _ _ _).2 hb) (by
      rw [← Category.assoc, hab, Category.assoc])
    obtain ⟨f, rfl⟩ := exists_lift_of_isConeFamily hs hP hf
    simp only [← Category.assoc, cancel_mono] at h₁ h₂
    exact ⟨f, (hc _ _ _).1 hf, h₁, h₂⟩

/-- For cones with cone point in `P` there is nothing to check. -/
private theorem isColimitOverCone_rigid (hs : s ≫ π = 𝟙 U) (hP : IsSieve P)
    (he' : P (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ e))))
    {s' : U ⟶ (rigid π s (fullSubcategory U P) : SSet.{u})} (hs' : s' ≫ (rigid π s _).ι = s) :
    IsColimitOverCone ((rigid π s (fullSubcategory U P)).ι ≫ π) (c ≫ s') e := by
  have hs₂ : s' ≫ (rigid π s (fullSubcategory U P)).ι ≫ π = 𝟙 U := by rw [reassoc_of% hs', hs]
  have he₀ : Subcomplex.range e ≤ fullSubcategory U P := by
    refine range_le_fullSubcategory_of_vertices _ _ fun z ↦ ?_
    obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := simplicialJoin_vertex_mem_range _ _ z
    · have h := hP (⋆[SSet.yonedaEquiv.symm x, 𝟙 (Δ[0] : SSet.{u})] ≫ e)
      rw [reassoc_of% simplicialJoinInl_naturality, reassoc_of% simplicialJoinInr_naturality,
        Category.id_comp, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply] at h
      exact h he'
    · rwa [← app_point _ y] at he'
  have key {T : SSet.{u}} (v : T ⟶ (rigid π s (fullSubcategory U P) : SSet.{u})) (w : T ⟶ _)
      (hv : v ≫ (rigid π s (fullSubcategory U P)).ι ≫ π = w ≫ e) : v = w ≫ e ≫ s' := by
    rw [← cancel_mono (rigid π s (fullSubcategory U P)).ι, Category.assoc, Category.assoc, hs',
      ← reassoc_of% hv, rigid_comp]
    rw [hv]
    rintro n _ ⟨z, rfl⟩
    exact he₀ n ⟨w.app n z, rfl⟩
  intro n a b ha hb hab
  have he : simplicialJoinInl _ _ ≫ e = c := by
    rw [ha.base_eq, Category.assoc, hs₂, Category.comp_id]
  refine ⟨⋆[𝟙 _, stdSimplex.isTerminalObj₀.from _] ≫ e ≫ s', ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [reassoc_of% simplicialJoinInl_naturality, Category.id_comp, reassoc_of% he]
  · simp only [Category.assoc, hs₂, Category.comp_id]
  · refine Eq.trans ?_ (key a _ ha.2).symm
    simp only [← Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id]
    rw [stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (stdSimplex.isTerminalObj₀.from _)]
  · refine Eq.trans ?_ (key b
      (⋆[𝟙 _, stdSimplex.isTerminalObj₀.from _] ≫ ⋆[simplicialJoinInl K _, 𝟙 _])
      (by rw [hb.2, Category.assoc])).symm
    simp only [← Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]

end Rigid

/-- Let `P` be a property of objects of `U` which holds for the source of each map to an object with
this property. Let `U₀ ⊆ U₁` be full subcategories of `U`, and suppose that `h` is given at the
objects outside of `U₀` by colimits over the relative slices of `U₀`, for the cones whose cone point
does not have the property `P`. Then `h` is also given at each object by a colimit over the relative
slice of `U₁`, for the same cones. -/
theorem isColimitOverCone_linkEvaluation_of_le [U.Quasicategory] [O.Quasicategory]
    (hq : categoricalFibrations q) {P : ObjectProperty U.HomotopyCategory}
    (hP : ∀ ε : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ U,
      P (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ ε))) →
        P (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ ε))))
    (i₀ : U₀ ⟶ U) [Mono i₀] (hi₀ : IsFullOnVertices i₀)
    (i₁ : U₁ ⟶ U) [Mono i₁] (hi₁ : IsFullOnVertices i₁) (a : U₀ ⟶ U₁) (ha : a ≫ i₁ = i₀)
    (H : ∀ x : U _⦋0⦌, x ∉ Set.range (i₀.app (op ⦋0⦌)) →
      ∀ e : simplicialJoin (simplicialJoin (relativeLink i₀ (SSet.yonedaEquiv.symm x)) Δ[0])
          (Δ[0] : SSet.{u}) ⟶ U,
        simplicialJoinInl _ _ ≫ e = linkEvaluation i₀ (SSet.yonedaEquiv.symm x) →
          ¬ P (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ e))) →
            IsColimitOverCone q (linkEvaluation i₀ (SSet.yonedaEquiv.symm x) ≫ h) (e ≫ h ≫ q))
    (x : U _⦋0⦌)
    (e : simplicialJoin (simplicialJoin (relativeLink i₁ (SSet.yonedaEquiv.symm x)) Δ[0])
      (Δ[0] : SSet.{u}) ⟶ U)
    (he : simplicialJoinInl _ _ ≫ e = linkEvaluation i₁ (SSet.yonedaEquiv.symm x))
    (he' : ¬ P (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ e)))) :
    IsColimitOverCone q (linkEvaluation i₁ (SSet.yonedaEquiv.symm x) ≫ h) (e ≫ h ≫ q) := by
  let π := pullback.snd q (h ≫ q)
  let s : U ⟶ pullback q (h ≫ q) := liftSection q h rfl
  have hs : s ≫ π = 𝟙 U := pullback.lift_snd _ _ _
  have hs₁ : s ≫ pullback.fst q (h ≫ q) = h := pullback.lift_fst _ _ _
  have hπ : categoricalFibrations π := MorphismProperty.pullback_snd _ _ hq
  obtain ⟨s', hs'⟩ := exists_lift_rigid (π := π) (s := s) (N := fullSubcategory U P) (t := s)
    fun _ _ _ ↦ by rw [reassoc_of% hs]
  have hs₂ : s' ≫ (rigid π s (fullSubcategory U P)).ι ≫ π = 𝟙 U := by rw [reassoc_of% hs', hs]
  have sq := IsPullback.of_hasPullback q (h ≫ q)
  have key := isColimitOverCone_linkEvaluation_of_forall (h := s')
    (categoricalFibrations_rigid hs hP hπ)
    i₀ hi₀ i₁ hi₁ a ha (fun x hx e he ↦ ?_) x e he
  · rw [hs₂, Category.comp_id, isColimitOverCone_rigid_iff hs he' hs'] at key
    have := isColimitOverCone_of_isPullback_of_isColimitOverCone sq
      (by rw [Category.assoc, hs, Category.comp_id, he]) key
    rwa [Category.assoc, hs₁] at this
  · rw [hs₂, Category.comp_id]
    by_cases hx' : P (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ e)))
    · exact isColimitOverCone_rigid hs hP hx' hs'
    · refine (isColimitOverCone_rigid_iff hs hx' hs').2 (isColimitOverCone_of_isPullback sq ?_)
      rw [Category.assoc, hs₁]
      exact H x hx e he hx'

end

end HigherAlgebra.Quasicategory
