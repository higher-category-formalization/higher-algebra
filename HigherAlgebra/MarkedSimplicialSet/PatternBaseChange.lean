module

public import HigherAlgebra.MarkedSimplicialSet.CategoricalPattern
public import HigherAlgebra.ModelCategory.QuillenFibrantTest
public import HigherToposTheory.Chapter3.MarkedLimits
public import Mathlib.CategoryTheory.Comma.Over.Pullback
import HigherAlgebra.MarkedSimplicialSet.Cofibrations
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors

/-!
# Change of base for categorical patterns

For a compatible map of patterns, pullback preserves fibered objects. The comparison
uses the same cone shape and classifying diagram on the two sides. Postcomposition
preserves cofibrations and trivial fibrations, since both can be tested on the
underlying marked map. This gives the Quillen adjunction of HA B.2.9.
-/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory SSet
open HigherAlgebra.Quasicategory
open scoped Simplicial

universe u v w

namespace HigherAlgebra.MarkedOver

noncomputable section

section BaseChange

variable {X Y S T : SSet.{u}} {a : X ⟶ Y} {p : X ⟶ S} {q : Y ⟶ T} {f : S ⟶ T}

/-- Restricting a pullback family to a diagram is the same as restricting the
original family to the composite diagram. -/
private def restrictIso (h : IsPullback a p q f) {K : SSet.{u}} (b : K ⟶ S) :
    pullback p b ≅ pullback q (b ≫ f) :=
  IsPullback.isoIsPullback _ _ ((IsPullback.of_hasPullback p b).paste_horiz h)
    (IsPullback.of_hasPullback q (b ≫ f))

private theorem restrictSquare (h : IsPullback a p q f) {K : SSet.{u}} (b : K ⟶ S) :
    IsPullback (restrictIso h b).hom (pullback.snd p b) (pullback.snd q (b ≫ f)) (𝟙 K) := by
  apply IsPullback.of_horiz_isIso
  constructor
  rw [Category.comp_id]
  exact IsPullback.isoIsPullback_hom_snd _ _ _ _

private theorem edgeOver (h : IsPullback a p q f) {K : SSet.{u}} {b : K ⟶ S}
    {e : (Δ[1] : SSet.{u}) ⟶ X} {k : (Δ[1] : SSet.{u}) ⟶ K} (he : e ≫ p = k ≫ b)
    (hc : IsCocartesianEdgeOver q (b ≫ f) (e ≫ a) k) :
    IsCocartesianEdgeOver p b e k := by
  obtain ⟨w, hc⟩ := hc
  refine ⟨he, isCocartesianEdge_of_isPullback (restrictSquare h b) _ ?_⟩
  have eq : pullback.lift e k he ≫ (restrictIso h b).hom = pullback.lift (e ≫ a) k w := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      unfold restrictIso
      rw [IsPullback.isoIsPullback_hom_fst, pullback.lift_fst_assoc]
    · rw [Category.assoc, pullback.lift_snd]
      unfold restrictIso
      rw [IsPullback.isoIsPullback_hom_snd, pullback.lift_snd]
  rwa [eq]

private theorem classified (h : IsPullback a p q f) {K : SSet.{u}} (b : simplicialLeftCone K ⟶ S)
    (hc : IsClassifiedByLimitDiagram (pullback.snd q (b ≫ f))) :
    IsClassifiedByLimitDiagram (pullback.snd p b) := by
  obtain ⟨χ, hc, hl⟩ := hc
  refine ⟨χ, ?_, hl⟩
  simpa only [CategoryTheory.Functor.map_id, Category.id_comp] using
    hc.of_isPullback (restrictSquare h b)

private theorem sections (h : IsPullback a p q f) [InnerFibration q]
    {K : SSet.{u}} (b : simplicialLeftCone K ⟶ S)
    (hc : IsCocartesianFibration (pullback.snd q (b ≫ f)))
    (hs : CocartesianSectionsAreLimits q (b ≫ f)) :
    CocartesianSectionsAreLimits p b := by
  intro s hsb he
  apply isRelativeLimitDiagram_of_isPullback h
  apply hs
  · rw [Category.assoc, h.w, ← Category.assoc, hsb]
  intro e
  apply IsCocartesianEdgeOver.of_isLocallyCocartesianEdge hc
  · rw [Category.assoc, Category.assoc, h.w, ← Category.assoc s, hsb]
  · rw [← Category.assoc]
    exact (isLocallyCocartesianEdge_iff_of_isPullback h _).1 (he e).isLocallyCocartesianEdge

end BaseChange

/-- View an object over the marked base as a marked object over the underlying
simplicial set, remembering that marked edges have marked image. -/
@[expose] public def fromOver (B : MarkedSSet.{u}) : Over B ⥤ MarkedOver B.marked where
  obj X := ⟨MarkedSSetOver.mk X.left X.hom.hom, fun _ he ↦ X.hom.map_mem he⟩
  map {X Y} g := ObjectProperty.homMk (Over.homMk g.left (by
    apply MarkedSSet.hom_ext
    change g.left.hom ≫ Y.hom.hom = X.hom.hom
    exact congrArg MarkedSSet.Hom.hom (Over.w g)))

private def overEquiv (B : MarkedSSet.{u}) : MarkedOver B.marked ≌ Over B :=
  CategoryTheory.Equivalence.mk (toOver B) (fromOver B) (Iso.refl _) (Iso.refl _)

variable {B B' : MarkedSSet.{u}} {T : Set ((Δ[2] : SSet.{u}) ⟶ B.obj)}
  {T' : Set ((Δ[2] : SSet.{u}) ⟶ B'.obj)} {A : Type v} {A' : Type w}
  {K : A → SSet.{u}} {K' : A' → SSet.{u}}
  {p : ∀ α, simplicialLeftCone (K α) ⟶ B.obj}
  {p' : ∀ β, simplicialLeftCone (K' β) ⟶ B'.obj}

private theorem marking {X Y : MarkedSSet.{u}} {a : X ⟶ Y} {g : X ⟶ B} {q : Y ⟶ B'}
    {f : B ⟶ B'} (pb : IsPullback a g q f) (ht : ∀ σ ∈ T, σ ≫ f.hom ∈ T')
    (h : HasCocartesianMarking B'.marked T' (MarkedSSetOver.mk Y q.hom)) :
    HasCocartesianMarking B.marked T (MarkedSSetOver.mk X g.hom) := by
  have H : IsPullback a.hom g.hom q.hom f.hom := pb.map MarkedSSet.forget
  refine ⟨(innerFibration_iff _).2 (innerFibrations.of_isPullback H
    ((innerFibration_iff _).1 h.1)), ?_, ?_, ?_⟩
  · intro e he
    exact isCocartesianFibration_of_isPullback (restrictSquare H e) (h.2.1 _ (f.map_mem he))
  · intro e
    change e ∈ X.marked ↔ e ≫ g.hom ∈ B.marked ∧
      IsCocartesianEdgeOver g.hom (e ≫ g.hom) e (𝟙 _)
    rw [MarkedSSet.mem_marked_iff_of_isPullback pb, isCocartesianEdgeOver_id_iff,
      isLocallyCocartesianEdge_iff_of_isPullback H]
    have hy : e ≫ a.hom ∈ Y.marked ↔
        (e ≫ a.hom) ≫ q.hom ∈ B'.marked ∧ IsLocallyCocartesianEdge q.hom (e ≫ a.hom) :=
      (h.2.2.1 _).trans (and_congr_right fun _ => isCocartesianEdgeOver_id_iff _ _)
    rw [hy, Category.assoc, H.w, ← Category.assoc]
    exact ⟨fun he => ⟨he.2, he.1.2⟩, fun he => ⟨⟨f.map_mem he.1, he.2⟩, he.1⟩⟩
  · intro e he σ hσ w
    change e ≫ g.hom = stdSimplex.δ (2 : Fin 3) ≫ σ at w
    refine edgeOver H w (h.2.2.2 _ (a.map_mem he) _ (ht σ hσ) ?_)
    change (e ≫ a.hom) ≫ q.hom = _ ≫ σ ≫ f.hom
    rw [Category.assoc, H.w, ← Category.assoc, w, Category.assoc]

/-- Pullback along a compatible map preserves fibered objects. The index types
of the two families can be in different universes. -/
public theorem isPatternFibered_pullback (hp' : IsCategoricalPattern B'.obj B'.marked T' K' p')
    (f : B ⟶ B') (ht : ∀ σ ∈ T, σ ≫ f.hom ∈ T')
    (hcone : ∀ α, (⟨K α, p α ≫ f.hom⟩ : Σ J : SSet.{u}, simplicialLeftCone J ⟶ B'.obj) ∈
      Set.range (fun β ↦ ⟨K' β, p' β⟩))
    (Z : MarkedOver B'.marked) (hz : IsPatternFibered B'.marked T' p' Z.obj) :
    IsPatternFibered B.marked T p
      (((toOver B' ⋙ Over.pullback f ⋙ fromOver B).obj Z).obj) := by
  let q := ((toOver B').obj Z).hom
  have pb := IsPullback.of_hasPullback q f
  have H : IsPullback (pullback.fst q f).hom (pullback.snd q f).hom q.hom f.hom :=
    pb.map MarkedSSet.forget
  have : InnerFibration q.hom := hz.1.1
  -- Transport shape and cone together, without identifying the two index types.
  have target (α : A) :
      IsClassifiedByLimitDiagram (pullback.snd q.hom (p α ≫ f.hom)) ∧
      IsCocartesianFibration (pullback.snd q.hom (p α ≫ f.hom)) ∧
      CocartesianSectionsAreLimits q.hom (p α ≫ f.hom) := by
    let P : (Σ J : SSet.{u}, simplicialLeftCone J ⟶ B'.obj) → Prop := fun d =>
      IsClassifiedByLimitDiagram (pullback.snd q.hom d.2) ∧
      IsCocartesianFibration (pullback.snd q.hom d.2) ∧
      CocartesianSectionsAreLimits q.hom d.2
    change P ⟨K α, p α ≫ f.hom⟩
    obtain ⟨β, hβ⟩ := hcone α
    rw [← hβ]
    exact ⟨hz.2.1 β, hz.1.isCocartesianFibration_pullback_snd _
      (hp'.2.2 β).1 (hp'.2.2 β).2, hz.2.2 β⟩
  exact ⟨marking pb ht hz.1, fun α => classified H (p α) (target α).1,
    fun α => sections H (p α) (target α).2.1 (target α).2.2⟩

/-- In a model structure with underlying monomorphisms as cofibrations, the
trivial fibration test only depends on the map of marked simplicial sets. -/
private theorem trivialFibrations_iff (B : MarkedSSet.{u}) [ModelCategory (MarkedOver B.marked)]
    (h : ∀ ⦃X Y : MarkedOver B.marked⦄ (i : X ⟶ Y), Cofibration i ↔ Mono i.hom.left.hom)
    {X Y : MarkedOver B.marked} (g : X ⟶ Y) :
    trivialFibrations (MarkedOver B.marked) g ↔
      (MorphismProperty.monomorphisms SSet.{u} |>.inverseImage MarkedSSet.forget).rlp
        g.hom.left := by
  let M := (MorphismProperty.monomorphisms SSet.{u}).inverseImage MarkedSSet.forget
  have eq : HomotopicalAlgebra.cofibrations (MarkedOver B.marked) =
      M.inverseImage (forgetBase B.marked) := by
    ext A D i
    exact (cofibration_iff i).symm.trans (h i)
  rw [← cofibrations_rlp, eq]
  exact rlp_inverseImage_forgetBase_iff M g

/-- Postcomposition along a compatible map of patterns is left Quillen for
any model structures with the specified cofibrations and fibrant objects. -/
public theorem isQuillenAdjunction_pattern
    [ModelCategory (MarkedOver B.marked)] [ModelCategory (MarkedOver B'.marked)]
    (hp' : IsCategoricalPattern B'.obj B'.marked T' K' p')
    (f : B ⟶ B') (ht : ∀ σ ∈ T, σ ≫ f.hom ∈ T')
    (hcone : ∀ α, (⟨K α, p α ≫ f.hom⟩ : Σ J : SSet.{u}, simplicialLeftCone J ⟶ B'.obj) ∈
      Set.range (fun β ↦ ⟨K' β, p' β⟩))
    (hc : ∀ ⦃X Y : MarkedOver B.marked⦄ (i : X ⟶ Y), Cofibration i ↔ Mono i.hom.left.hom)
    (hz : ∀ X : MarkedOver B.marked, IsFibrant X ↔ IsPatternFibered B.marked T p X.obj)
    (hc' : ∀ ⦃X Y : MarkedOver B'.marked⦄ (i : X ⟶ Y), Cofibration i ↔ Mono i.hom.left.hom)
    (hz' : ∀ X : MarkedOver B'.marked, IsFibrant X ↔ IsPatternFibered B'.marked T' p' X.obj) :
    ∃ adj : (toOver B ⋙ Over.map f ⋙ fromOver B') ⊣
        (toOver B' ⋙ Over.pullback f ⋙ fromOver B), IsQuillenAdjunction adj := by
  let adj : (toOver B ⋙ Over.map f ⋙ fromOver B') ⊣
      (toOver B' ⋙ Over.pullback f ⋙ fromOver B) :=
    ((overEquiv B).toAdjunction.comp (Over.mapPullbackAdj f)).comp
      (overEquiv B').symm.toAdjunction
  refine ⟨adj, isQuillenAdjunction_of_fibrant_pullback adj ?_ ?_ ?_⟩
  · intro X Y i hi
    exact (cofibration_iff _).mp ((hc' _).mpr ((hc i).mp ((cofibration_iff i).mpr hi)))
  · intro X Y g hg
    exact ((mem_trivialFibrations_iff _).mp ((trivialFibrations_iff B' hc' _).mpr
      ((trivialFibrations_iff B hc g).mp hg))).2
  · intro Z hZ
    exact (hz _).mpr (isPatternFibered_pullback hp' f ht hcone Z ((hz' Z).mp hZ))

end

end HigherAlgebra.MarkedOver
