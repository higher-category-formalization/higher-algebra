module

public import HigherAlgebra.Quasicategory.ColimitPreservingSubcategory
public import HigherAlgebra.Quasicategory.FunctorRestriction
public import HigherToposTheory.Chapter6.FiniteLimitCompletionSelectedFibers
import HigherAlgebra.Limits.SubcategoryColimits
import HigherAlgebra.Quasicategory.RestrictionOnHomotopyClasses
import HigherToposTheory.Chapter4.CombinatorialModelNerveLimits
import HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria
import HigherToposTheory.Chapter6.FiniteLimitConeFiberSelection
import HigherToposTheory.Chapter6.GeometricPresheafFactorization
import HigherToposTheory.Chapter6.ToposSectionProperties

/-!
# Colimits of ∞-categories with colimits

Let `q` be a small colimit cone in the ∞-category `Cat_∞(𝒦)` of ∞-categories with `𝒦`-indexed
colimits, and let `c` be a colimit cone in `Cat_∞` on the same diagram. We show that the comparison
functor `F` from the point of `c` to the point of `q` restricts equivalently from the functors that
preserve `𝒦`-indexed colimits to the functors whose composites with the legs of `c` do
(`exists_ambientColimit_and_restrictsEquivalently`).

It suffices to compare homotopy classes of functors to `E` and to its cotensors `Fun(K, E)`. Since
`Cat_∞(𝒦)` is a subcategory of `Cat_∞`, this is a statement on colimits in a subcategory and in the
ambient category.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Quasicategories
open HigherToposTheory.CocompletionInclusionAdjoint HigherToposTheory.FiniteLimitColimit
open HigherToposTheory.GeometricPresheafFactorization (exists_catInfinity_comparisonTriangle)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- The functors out of the apex of a cocone in `Cat_∞` whose composites with all legs of the cocone
preserve colimits. -/
public abbrev PreservesColimitsOnLegs (𝒦 : ObjectProperty SSet.{u}) {J : SSet.{u + 1}}
    (c : simplicialRightCone J ⟶ catInfinity.{u}) (E : SSet.{u})
    (G : (coconeApex c).val ⟶ E) : Prop :=
  ∀ j : J _⦋0⦌, PreservesColimitsIndexedBy 𝒦 (coconeLegFunctor c j ≫ G)

variable {𝒦 : ObjectProperty SSet.{u}} {J T : SSet.{u + 1}}

/-- Whether the composites with all legs preserve colimits depends only on the homotopy class. -/
public theorem preservesColimitsOnLegs_iff_of_areHomotopic (𝒦 : ObjectProperty SSet.{u})
    (c : simplicialRightCone J ⟶ catInfinity.{u})
    {E : SmallQuasicategory.{u}} {f g : (coconeApex c).val ⟶ E.val} (h : AreHomotopic f g) :
    PreservesColimitsOnLegs 𝒦 c E.val f ↔ PreservesColimitsOnLegs 𝒦 c E.val g :=
  have : E.val.Quasicategory := E.property
  forall_congr' fun _ ↦ ⟨fun hf ↦ hf.of_areHomotopic (h.comp_left _),
    fun hg ↦ hg.of_areHomotopic (h.symm.comp_left _)⟩

theorem exists_iso_subcategory (𝒦 : ObjectProperty SSet.{u}) :
    ∃ e : catInfinityColimit 𝒦 ≅ (colimitPreservingSubcategory 𝒦 : SSet.{u + 1}),
      e.hom ≫ (colimitPreservingSubcategory 𝒦).ι = catInfinityColimitToCatInfinity 𝒦 :=
  ⟨_, catInfinityColimitIsoSubcategory_hom_ι 𝒦⟩

instance (𝒦 : ObjectProperty SSet.{u}) : Mono (catInfinityColimitToCatInfinity 𝒦) := by
  obtain ⟨e, he⟩ := exists_iso_subcategory 𝒦
  exact he ▸ mono_comp _ _

theorem range_catInfinityColimitToCatInfinity (𝒦 : ObjectProperty SSet.{u}) :
    Subcomplex.range (catInfinityColimitToCatInfinity 𝒦) = colimitPreservingSubcategory 𝒦 := by
  obtain ⟨e, he⟩ := exists_iso_subcategory 𝒦
  refine le_antisymm ?_ fun n x hx ↦ ⟨e.inv.app n ⟨x, hx⟩, ?_⟩ <;> rw [← he]
  · rintro n _ ⟨x, rfl⟩
    exact (e.hom.app n x).2
  · exact congrArg Subtype.val (ConcreteCategory.congr_hom (e.inv_hom_id_app n) ⟨x, hx⟩)

/-- A map to `Cat_∞` factors through the subcategory if and only if its image lies in it. -/
public theorem exists_comp_catInfinityColimit_iff (b : T ⟶ catInfinity.{u}) :
    (∃ q : T ⟶ catInfinityColimit 𝒦, q ≫ catInfinityColimitToCatInfinity 𝒦 = b) ↔
      Subcomplex.range b ≤ colimitPreservingSubcategory 𝒦 := by
  rw [exists_comp_eq_iff_range_le, range_catInfinityColimitToCatInfinity]

/-- The ∞-categories with colimits and the functors that preserve them form a subcategory. -/
theorem isEdgeDetermined_range (𝒦 : ObjectProperty SSet.{u}) :
    IsEdgeDeterminedSubcomplex (Subcomplex.range (catInfinityColimitToCatInfinity 𝒦)) := by
  rw [range_catInfinityColimitToCatInfinity]
  exact catInfinitySubcategory_isEdgeDetermined _ _

/-- The edge of a functor lies in the subcategory if and only if its source and target have colimits
and the functor preserves them. -/
theorem exists_eq_completionEdge_iff {C D : SmallQuasicategory.{u}} (f : C.val ⟶ D.val) :
    (∃ e, e ≫ catInfinityColimitToCatInfinity 𝒦 = completionEdge f) ↔
      AdmitsColimitsIndexedBy 𝒦 C.val ∧ AdmitsColimitsIndexedBy 𝒦 D.val ∧
        PreservesColimitsIndexedBy 𝒦 f := by
  have h := mem_catInfinitySubcategory_one_iff
    (P := fun X : SmallQuasicategory.{u} ↦ AdmitsColimitsIndexedBy 𝒦 X.1)
    (R := fun _ _ f ↦ PreservesColimitsIndexedBy 𝒦 f)
    (fun C _ ↦ PreservesColimitsIndexedBy.id 𝒦 C.1) ((catInfinity.edgeEquiv C D).symm f)
  rw [Equiv.apply_symm_apply] at h
  refine ((exists_comp_catInfinityColimit_iff _).trans ?_).trans h
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]

/-- The values of a diagram in the subcategory have colimits. -/
theorem admitsColimits_of_comp (q : T ⟶ catInfinityColimit 𝒦) {v : (Δ[0] : SSet.{u + 1}) ⟶ T}
    {w : (Δ[0] : SSet.{u + 1}) ⟶ catInfinity.{u}}
    (h : v ≫ q ≫ catInfinityColimitToCatInfinity 𝒦 = w) :
    AdmitsColimitsIndexedBy 𝒦 (catInfinity.vertexEquiv (SSet.yonedaEquiv w)).val := by
  rw [← h, SSet.yonedaEquiv_comp]
  exact ((range_le_catInfinitySubcategory_iff _).1
    ((exists_comp_catInfinityColimit_iff _).1 ⟨q, rfl⟩)).1 _

theorem isArrow_completionEdge {C D : SmallQuasicategory.{u}} (f : C.val ⟶ D.val) :
    IsArrow (completionEdge f) (catInfinity.vertexEquiv.symm C)
      (catInfinity.vertexEquiv.symm D) := by
  have h {v : (Δ[0] : SSet.{u + 1}) ⟶ catInfinity.{u}} {A : SmallQuasicategory.{u}}
      (h : catInfinity.vertexEquiv (SSet.yonedaEquiv v) = A) :
      v = SSet.const (catInfinity.vertexEquiv.symm A) := by
    subst h
    rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  exact isArrow_iff.2
    ⟨h (CatEdge.edgeSource_edgeEquiv_symm f), h (CatEdge.edgeTarget_edgeEquiv_symm f)⟩

theorem exists_completionEdge_eq {C D : SmallQuasicategory.{u}}
    {e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}} (h : IsArrow e (catInfinity.vertexEquiv.symm C)
      (catInfinity.vertexEquiv.symm D)) : ∃ f : C.val ⟶ D.val, completionEdge f = e := by
  have h' {v : (Δ[0] : SSet.{u + 1}) ⟶ catInfinity.{u}} {A : SmallQuasicategory.{u}}
      (h : v = SSet.const (catInfinity.vertexEquiv.symm A)) :
      catInfinity.vertexEquiv (SSet.yonedaEquiv v) = A := by
    rw [h, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  refine ⟨catInfinity.edgeEquiv C D ⟨e, h' (isArrow_iff.1 h).1, h' (isArrow_iff.1 h).2⟩, ?_⟩
  rw [completionEdge, Equiv.symm_apply_apply]

theorem exists_vertex_eq {E : SmallQuasicategory.{u}} (hE : AdmitsColimitsIndexedBy 𝒦 E.val) :
    ∃ x, (catInfinityColimitToCatInfinity 𝒦).app (op ⦋0⦌) x = catInfinity.vertexEquiv.symm E := by
  obtain ⟨e, he⟩ := (exists_eq_completionEdge_iff (𝒦 := 𝒦) (𝟙 E.val)).2 ⟨hE, hE, .id 𝒦 _⟩
  exact ⟨_, (he ▸ isArrow_completionEdge (𝟙 E.val)).1⟩

/-- Triangles in `Cat_∞` are homotopy commutative triangles of functors. -/
theorem isTriangle_iff {C D E : SmallQuasicategory.{u}} {f : C.val ⟶ D.val} {g : D.val ⟶ E.val}
    {h : C.val ⟶ E.val} : IsTriangle (completionEdge f) (completionEdge g) (completionEdge h) ↔
      AreHomotopic (f ≫ g) h :=
  ⟨fun ⟨σ, h₂, h₀, h₁⟩ ↦ (catInfinity_twoSimplex_areHomotopic σ h₂ h₀ h₁).symm,
    exists_catInfinity_comparisonTriangle f g h⟩

theorem const_eq_completionEdge (E : SmallQuasicategory.{u}) :
    (SSet.const (catInfinity.vertexEquiv.symm E) : (Δ[1] : SSet.{u + 1}) ⟶ _) =
      completionEdge (𝟙 E.val) := by
  have h := CatEdge.degenerateEdge_eq_identity (SSet.const (catInfinity.vertexEquiv.symm E))
  rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply, SSet.comp_const] at h
  exact h

section Comparison

variable {q : simplicialRightCone J ⟶ catInfinityColimit.{u} 𝒦} (hq : IsColimitDiagram q)
  {c : simplicialRightCone J ⟶ catInfinity.{u}} (hc : IsColimitDiagram c)
  {t : simplicialJoin J (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}}
  (ht₀ : joinIntervalConeInclusion J 0 ≫ t = c)
  (ht₁ : joinIntervalConeInclusion J 1 ≫ t = q ≫ catInfinityColimitToCatInfinity 𝒦)
  {F : (coconeApex c).val ⟶ (coconeApex (q ≫ catInfinityColimitToCatInfinity 𝒦)).val}
  (hF : simplicialJoinInr J Δ[1] ≫ t = completionEdge F)
  (hDiag : simplicialRightConeDiagram.app J ≫ c =
    simplicialRightConeDiagram.app J ≫ q ≫ catInfinityColimitToCatInfinity 𝒦)
  {E : SmallQuasicategory.{u}} (hE : AdmitsColimitsIndexedBy 𝒦 E.val)

include hq hc ht₀ ht₁ hF hE hDiag in
/-- A functor out of the colimit in `Cat_∞` whose composites with the legs preserve colimits extends
to the colimit in the subcategory. -/
theorem exists_extension (G : (coconeApex c).val ⟶ E.val)
    (hG : PreservesColimitsOnLegs 𝒦 c E.val G) :
    ∃ H, PreservesColimitsIndexedBy 𝒦 H ∧ AreHomotopic (F ≫ H) G := by
  have : E.val.Quasicategory := E.property
  obtain ⟨x, hx⟩ := exists_vertex_eq hE
  have hGa := isArrow_iff.1 (isArrow_completionEdge G)
  obtain ⟨h, h₀, h₁, hT⟩ := exists_isTriangle_of_legs (isEdgeDetermined_range 𝒦) hc hq ht₀ ht₁
    (hGa.1.trans (conePoint_eq_const c).symm) (hGa.2.trans (congrArg _ hx.symm)) fun j k hk ↦ by
      obtain ⟨j, rfl⟩ := SSet.yonedaEquiv.symm.surjective j
      rw [coconeLeg_eq_edgeEquiv] at hk
      obtain ⟨k, rfl⟩ := exists_completionEdge_eq
        (hk.isArrow_comp (isArrow_completionEdge _) (isArrow_completionEdge G))
      refine (exists_eq_completionEdge_iff k).2
        ⟨?_, hE, (hG j).of_areHomotopic (isTriangle_iff.1 hk)⟩
      exact admitsColimits_of_comp (v := SSet.yonedaEquiv.symm j) _
        ((congrArg (_ ≫ ·) ((Category.assoc _ q _).trans hDiag.symm)).trans
          (coconeLeg_source c _).symm)
  have hArr : IsArrow (h ≫ catInfinityColimitToCatInfinity 𝒦)
      (catInfinity.vertexEquiv.symm (coconeApex (q ≫ catInfinityColimitToCatInfinity 𝒦)))
      (catInfinity.vertexEquiv.symm E) := by
    refine isArrow_iff.2 ⟨?_, ?_⟩
    · rw [← Category.assoc, h₀, ← conePoint_eq_const]
      exact Category.assoc _ _ _
    · rw [← Category.assoc, h₁, SSet.const_comp, hx]
  obtain ⟨H, hH⟩ := exists_completionEdge_eq hArr
  rw [hF, ← hH, isTriangle_iff] at hT
  exact ⟨H, ((exists_eq_completionEdge_iff H).1 ⟨h, hH.symm⟩).2.2, hT⟩

include hq hc ht₀ ht₁ hF hE in
/-- Functors out of the colimit in the subcategory are homotopic if their restrictions to the
colimit in `Cat_∞` are. -/
theorem areHomotopic_of_comp {H H' : (coconeApex (q ≫ catInfinityColimitToCatInfinity 𝒦)).val ⟶
      E.val} (hH : PreservesColimitsIndexedBy 𝒦 H) (hH' : PreservesColimitsIndexedBy 𝒦 H')
    (h : AreHomotopic (F ≫ H) (F ≫ H')) : AreHomotopic H H' := by
  have : E.val.Quasicategory := E.property
  have := quasicategory_colimitPreservingSubcategory 𝒦
  have : (catInfinityColimit 𝒦).Quasicategory :=
    quasicategory_of_iso (catInfinityColimitIsoSubcategory 𝒦)
  have hD : AdmitsColimitsIndexedBy 𝒦
      (coconeApex (q ≫ catInfinityColimitToCatInfinity 𝒦)).val := admitsColimits_of_comp q rfl
  have hEdge {H} (hH : PreservesColimitsIndexedBy 𝒦 H) :=
    (exists_eq_completionEdge_iff (𝒦 := 𝒦) H).2 ⟨hD, hE, hH⟩
  obtain ⟨x, hx⟩ := exists_vertex_eq hE
  have hEnds {H : (coconeApex (q ≫ catInfinityColimitToCatInfinity 𝒦)).val ⟶ E.val}
      {e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinityColimit 𝒦}
      (he : e ≫ catInfinityColimitToCatInfinity 𝒦 = completionEdge H) :
      stdSimplex.δ (1 : Fin 2) ≫ e = simplicialRightConePoint.app J ≫ q ∧
        stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const x := by
    have h := isArrow_iff.1 (he ▸ isArrow_completionEdge H)
    constructor <;> apply (cancel_mono (catInfinityColimitToCatInfinity 𝒦)).1
    · exact (Category.assoc _ _ _).trans (h.1.trans ((conePoint_eq_const _).symm.trans
        (Category.assoc _ _ _).symm))
    · exact (Category.assoc _ _ _).trans (h.2.trans (congrArg _ hx.symm))
  obtain ⟨e, he⟩ := hEdge hH
  obtain ⟨e', he'⟩ := hEdge hH'
  have hT := (isTriangle_const_of_isTriangle (isEdgeDetermined_range 𝒦) hc hq ht₀ ht₁
    (hEnds he).1 (hEnds he).2 (hEnds he').1 (hEnds he').2 (g := completionEdge (F ≫ H'))
    (by rw [hF, he]; exact isTriangle_iff.2 h)
    (by rw [hF, he']; exact isTriangle_iff.2 (.refl _))).map (catInfinityColimitToCatInfinity 𝒦)
  rw [he, he', SSet.const_comp, hx, const_eq_completionEdge, isTriangle_iff,
    Category.comp_id] at hT
  exact hT

end Comparison

/-- Let `q` be a small colimit cocone in `Cat_∞(𝒦)`, and let `c` be a colimit cocone in `Cat_∞` on
the same diagram. It comes with a map `t` to `q`, hence with a functor `F` between the points. Then
`F` restricts equivalently from the functors that preserve `𝒦`-indexed colimits to the functors
whose composites with the legs of `c` do. -/
public theorem exists_ambientColimit_and_restrictsEquivalently [FunctorToTypes.Small.{u} J]
    (q : simplicialRightCone J ⟶ catInfinityColimit.{u} 𝒦) (hq : IsColimitDiagram q) :
    let d := q ≫ catInfinityColimitToCatInfinity 𝒦
    ∃ (c : simplicialRightCone J ⟶ catInfinity.{u})
      (F : (coconeApex c).val ⟶ (coconeApex d).val)
      (t : simplicialJoin J (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}),
      IsColimitDiagram c ∧
      joinIntervalConeInclusion J 0 ≫ t = c ∧
      joinIntervalConeInclusion J 1 ≫ t = d ∧
      simplicialJoinInr J Δ[1] ≫ t = completionEdge F ∧
      ∀ (E : SSet.{u}) [E.Quasicategory], AdmitsColimitsIndexedBy 𝒦 E →
        RestrictsEquivalently F (PreservesColimitsIndexedBy 𝒦) (PreservesColimitsOnLegs 𝒦 c E) := by
  intro d
  obtain ⟨c, hDiag, hc⟩ :=
    exists_small_colimitDiagram_catInfinity (K := J) (simplicialRightConeDiagram.app J ≫ d)
  obtain ⟨t, ht₀, ht₁⟩ := exists_interval_of_isColimitDiagram hc hDiag.symm
  have hEnd (i : Fin 2) : stdSimplex.δ i.rev ≫ simplicialJoinInr J Δ[1] ≫ t =
      simplicialRightConePoint.app J ≫ joinIntervalConeInclusion J i ≫ t :=
    (congrArg (· ≫ t) (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 J)
      (stdSimplex.δ i.rev))).symm
  obtain ⟨F, hF⟩ := exists_completionEdge_eq (C := coconeApex c) (D := coconeApex d)
    (isArrow_iff.2 ⟨(hEnd 0).trans (ht₀ ▸ (conePoint_eq_const c)),
      (hEnd 1).trans (ht₁ ▸ (conePoint_eq_const d))⟩)
  have hLegs (j : J _⦋0⦌) : PreservesColimitsIndexedBy 𝒦 (coconeLegFunctor c j ≫ F) := by
    obtain ⟨σ, h₂, h₀, h₁⟩ := exists_coconeLegTriangle t (SSet.yonedaEquiv.symm j)
    rw [ht₀, coconeLeg_eq_edgeEquiv] at h₂
    rw [ht₁, coconeLeg_comp] at h₁
    have hT : IsTriangle _ _ _ := ⟨σ, h₂, h₀.trans hF.symm, rfl⟩
    obtain ⟨k, hk⟩ := exists_completionEdge_eq
      (hT.isArrow_comp (isArrow_completionEdge _) (isArrow_completionEdge F))
    have : (coconeApex d).val.Quasicategory := (coconeApex d).property
    rw [← hk, isTriangle_iff] at hT
    exact ((exists_eq_completionEdge_iff k).1 ⟨_, (hk.trans h₁).symm⟩).2.2.of_areHomotopic hT.symm
  refine ⟨c, F, t, hc, ht₀, ht₁, hF.symm, fun E _ hE ↦ ?_⟩
  have hE' (K : SSet.{u}) : AdmitsColimitsIndexedBy 𝒦 ((ihom K).obj E) :=
    fun _ hL d ↦ exists_colimitDiagram_functorSimplicialSet d fun _ ↦ hE hL _
  have h (K : SSet.{u}) {A : SSet.{u}} (G : A ⟶ (ihom K).obj E) :=
    ColimitPreservingSubcategoryCriteria.preservesColimitsIndexedBy_functorSimplicialSet_iff hE G
  refine .of_homotopyClasses F (fun G hG j ↦ by rw [← Category.assoc]; exact (hLegs j).comp hG)
    (fun K G hG ↦ ?_)
    fun K H H' hH hH' ↦ areHomotopic_of_comp hq hc ht₀ ht₁ hF.symm
      (E := ⟨_, quasicategory_ihom K E⟩) (hE' K) ((h K H).2 hH) ((h K H').2 hH')
  obtain ⟨H, hH⟩ := exists_extension hq hc ht₀ ht₁ hF.symm hDiag
    (E := ⟨_, quasicategory_ihom K E⟩) (hE' K) G fun j ↦ (h K _).2 fun k ↦ hG k j
  exact ⟨H, (h K H).1 hH.1, hH.2⟩

end HigherAlgebra.Quasicategory
