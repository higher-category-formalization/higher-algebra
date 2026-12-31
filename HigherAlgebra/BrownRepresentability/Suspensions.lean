module

public import HigherAlgebra.BrownRepresentability.Differences
public import HigherAlgebra.BrownRepresentability.SliceSquares
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
import HigherAlgebra.BrownRepresentability.SliceProducts
import HigherAlgebra.Pointed.SuspensionGroup
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.SaturatedPushoutSquares
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion

/-!
# Repeated suspensions over an initial object

Let `O` be an initial object of a quasicategory `C`. The slice `C_{/O}` is pointed, and a pushout of
`O ⟵ T ⟶ O` in `C` is the image of a suspension in this slice. So the morphisms from the pushout
to an object `Z` are the same as the morphisms of the slice from a suspension to `O × Z`. They form
a group.

If `T` is compact, then so is the pushout, because finite colimits of compact objects are compact.
The result is `exists_suspension_family`: a family of compact objects with natural groups of
morphisms is contained in a family that also contains the pushouts of its members. The new family is
indexed by the pairs of an old index and a natural number.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherAlgebra.Pointed (IsSuspensionSquare)
open HigherToposTheory.SliceClassification (sliceOver sliceProj structEdge)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open LeanFormalizations.Quasicategories (IsInitial IsFinal IsZero
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial CategoryTheory.Prod

universe u w

namespace HigherAlgebra.BrownRepresentability

variable {C : SSet.{w}} [C.Quasicategory]

/-- The morphisms from a suspension to a zero object have differences. -/
private theorem hasDifferences_of_isPushoutSquare {s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C}
    (hs : IsPushoutSquare s) {t z v : C _⦋0⦌} {a b : Edge t z} {c d : Edge z v}
    (h : IsSquareWithSides s a b c d) (hz : IsZero C z) (e : mk v ⟶ mk z) : HasDifferences e := by
  have key (x : ((Δ[1] : SSet.{w}) ⊗ Δ[1]) _⦋0⦌) : (evalAtVertex x C).app (op ⦋0⦌)
      (SSet.functionSpaceVertexEquiv _ C s) = s.app (op ⦋0⦌) x :=
    evalAtVertex_app_functionSpaceVertexEquiv _ _
  have hs' : IsSuspensionSquare t v (SSet.functionSpaceVertexEquiv _ C s) :=
    ⟨⟨(key _).trans h.corners.1, (key _).trans h.corners.2.2.2,
      by rwa [key, h.corners.2.1], by rwa [key, h.corners.2.2.1]⟩, by rwa [Equiv.symm_apply_apply]⟩
  let (Y : C.HomotopyCategory) : Group (mk v ⟶ Y) := hs'.group (HomotopyCategory.objEquiv Y)
  obtain ⟨hz'⟩ := ((SimplicialMap.isHFinal_iff_isFinal z).2 hz.2).isTerminal_homotopyCategory
  rw [hz'.hom_ext e 1]
  exact hasDifferences_of_mul_comp fun Z Z' f g h ↦ hs'.mul_comp f g h

/-! ### Compact objects -/

omit [C.Quasicategory] in
/-- A pushout of compact objects is compact. -/
private theorem isCompactObject_of_isPushoutSquare {s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C}
    (hs : IsPushoutSquare s) {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c}
    {bc : Edge b c} (h : IsSquareWithSides s xa xb ac bc) (hx : IsCompactObject.{w, u} x)
    (ha : IsCompactObject.{w, u} a) (hb : IsCompactObject.{w, u} b) :
    IsCompactObject.{w, u} c := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h.corners
  have h := IsKappaCompactObject.of_isColimitDiagram_isKappaSmall.{0, w} hx.1
    (hasCardinalLT_of_finite (Λ[2, 0] : SSet.{w}).N _ le_rfl) _ hs fun k ↦ by
      change IsCompactObject.{w, u} (s.app (op ⦋0⦌)
        ((simplicialJoinInl _ Δ[0] ≫ horn20RightConeIsoSquare.hom).app (op ⦋0⦌) k))
      obtain h | h | h := LocalMorphismClasses.horn20_base_vertex_cases k <;> rwa [h]
  have hi : simplicialJoinInr (Λ[2, 0] : SSet.{w}) Δ[0] ≫ horn20RightConeIsoSquare.hom =
      SSet.const (squareShapeVertex 1 1) := SaturatedPushoutSquares.inr_horn20RightConeIsoSquare
  have hv : SSet.yonedaEquiv (simplicialJoinInr (Λ[2, 0] : SSet.{w}) Δ[0] ≫
      horn20RightConeIsoSquare.hom ≫ s) = s.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
    rw [← Category.assoc, hi, SSet.const_comp, SSet.yonedaEquiv_const]
  exact hv ▸ h

omit [C.Quasicategory] in
/-- An initial object is compact. -/
private theorem isCompactObject_of_isInitial
    (hC : HasSmallKappaFilteredColimits.{w, 0, u} C Cardinal.aleph0) {o : C _⦋0⦌}
    (ho : IsInitial C o) : IsCompactObject.{w, u} o := by
  let E : SSet.{w} := nerve (Discrete PEmpty.{w + 1})
  have hE (d) : IsEmpty (E.obj d) := ⟨fun x ↦ (x.obj 0).as.elim⟩
  have hE' : Limits.IsInitial E := isInitialNerveDiscretePEmpty
  let c : simplicialJoin E (Δ[0] : SSet.{w}) ⟶ C := SSet.const o
  have hv : SSet.yonedaEquiv (simplicialJoinInr E (Δ[0] : SSet.{w}) ≫ c) = o := by
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  have hc : IsColimitDiagram c :=
    (isColimitDiagram_iff_isInitial_of_isInitial hE' _).2 (hv.symm ▸ ho)
  have : IsEmpty E.N := ⟨fun x ↦ (hE _).false x.simplex⟩
  have h := IsKappaCompactObject.of_isColimitDiagram_isKappaSmall.{0, w} hC
    (hasCardinalLT_of_finite E.N _ le_rfl) _ hc fun k ↦ ((hE _).false k).elim
  exact (show colimitConeApex c = o from hv) ▸ h

/-! ### Suspensions in the slice over an initial object -/

/-- Let `z` be a zero object of the slice `C_{/y}` and let `t ⟶ z` be a morphism of the slice. The
pushout of `z ⟵ t ⟶ z` gives an object `t'` of the slice, whose image in `C` is a pushout, and the
image of each morphism `t' ⟶ z` has differences. -/
private theorem exists_next (hC : AdmitsSmallColimits.{u} C) (hC' : AdmitsFiniteColimits C.op)
    {y : C _⦋0⦌} {z t : (sliceOver y) _⦋0⦌} (hz : IsZero (sliceOver y) z) (e : Edge t z) :
    ∃ (t' : (sliceOver y) _⦋0⦌) (e' : Edge t' z) (s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C)
      (a b : Edge ((sliceProj y).app (op ⦋0⦌) z) ((sliceProj y).app (op ⦋0⦌) t')),
      IsPushoutSquare s ∧
        IsSquareWithSides s (e.map (sliceProj y)) (e.map (sliceProj y)) a b ∧
        HasDifferences (homMk (e'.map (sliceProj y))) := by
  have : (sliceOver y).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨s, t', a, b, hs, hs', h⟩ := exists_isPushoutSquare_slice hC e e
  obtain ⟨hz'⟩ := ((SimplicialMap.isHFinal_iff_isFinal z).2 hz.2).isTerminal_homotopyCategory
  obtain ⟨e', -⟩ : ∃ e' : Edge t' z, homMk e' = hz'.from _ :=
    exists_edge_of_homotopyCategory_hom (x := mk t') (y := mk z) _
  refine ⟨t', e', _, _, _, hs', h.comp (sliceProj y), ?_⟩
  refine HasDifferences.map (mapHomotopyCategory (sliceProj y)) (fun Z ↦ ?_)
    (hasDifferences_of_isPushoutSquare hs h hz (homMk e'))
  obtain ⟨R, ε, hε⟩ := exists_bijective_map_sliceProj_comp hC' y (HomotopyCategory.objEquiv Z)
  exact ⟨mk R, ε, fun t ↦ hε (HomotopyCategory.objEquiv t)⟩

/-- Let `S a` be compact objects, such that the sets of morphisms from `S a` are groups and
composition is multiplicative. There are an initial object `O` and compact objects `T (a, n)` with
`T (a, 0) = S a`. Each `T (a, n)` has a morphism to `O` with differences, and `T (a, n + 1)` is a
pushout of `O ⟵ T (a, n) ⟶ O`. -/
theorem exists_suspension_family (hC : AdmitsSmallColimits.{u} C)
    (hC' : AdmitsFiniteColimits C.op) {A : Type*} (S : A → C _⦋0⦌)
    (hS : ∀ a, ∃ _ : ∀ Z : C.HomotopyCategory, Group (mk (S a) ⟶ Z),
      ∀ ⦃Z Z' : C.HomotopyCategory⦄ (f g : mk (S a) ⟶ Z) (h : Z ⟶ Z'),
        (f * g) ≫ h = (f ≫ h) * (g ≫ h))
    (hS' : ∀ a, IsCompactObject.{w, u} (S a)) :
    ∃ (O : C _⦋0⦌) (T : A × ℕ → C _⦋0⦌) (e : ∀ i, Edge (T i) O), IsInitial C O ∧
      (∀ a, T (a, 0) = S a) ∧ (∀ i, IsCompactObject.{w, u} (T i)) ∧
      (∀ i, HasDifferences (homMk (e i))) ∧
      ∀ a n, ∃ (s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C) (i j : Edge O (T (a, n + 1))),
        IsPushoutSquare s ∧ IsSquareWithSides s (e (a, n)) (e (a, n)) i j := by
  obtain ⟨y, hy⟩ : ∃ y : C _⦋0⦌, IsInitial C y := by
    have hE : Limits.IsInitial (nerve (Discrete PEmpty.{w + 1}) : SSet.{w}) :=
      isInitialNerveDiscretePEmpty
    have : FunctorToTypes.Small.{u} (nerve (Discrete PEmpty.{w + 1}) : SSet.{w}) := fun d ↦
      have : IsEmpty ((nerve (Discrete PEmpty.{w + 1})).obj d) := ⟨fun x ↦ (x.obj 0).as.elim⟩
      inferInstance
    obtain ⟨c, -, hc⟩ := hC (hE.to C)
    exact ⟨_, (isColimitDiagram_iff_isInitial_of_isInitial hE c).1 hc⟩
  have : (sliceOver y).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨z, hz⟩ : ∃ z : (sliceOver y) _⦋0⦌, z = overcategoryVertex (Edge.id y) := ⟨_, rfl⟩
  have hzy : IsInitial C ((sliceProj y).app (op ⦋0⦌) z) := by
    rwa [hz, simplicialOvercategoryProjection_overcategoryVertex]
  have hz' : IsZero (sliceOver y) z := ⟨isInitial_slice hzy, hz ▸ isFinal_overcategoryVertex_id y⟩
  obtain ⟨i⟩ := (SimplicialMap.IsHInitial.of_isInitial hzy).isInitial_homotopyCategory
  obtain ⟨j⟩ := (SimplicialMap.IsHInitial.of_isInitial hy).isInitial_homotopyCategory
  obtain ⟨k⟩ := ((SimplicialMap.isHFinal_iff_isFinal z).2 hz'.2).isTerminal_homotopyCategory
  have hiso : IsIso (homMk (structEdge y z)) := by
    rw [i.hom_ext (homMk (structEdge y z)) (i.uniqueUpToIso j).hom]
    infer_instance
  -- The objects `S a` as objects of the slice over `y`.
  have hstart (a : A) : ∃ (t : (sliceOver y) _⦋0⦌) (e : Edge t z),
      (sliceProj y).app (op ⦋0⦌) t = S a ∧ HasDifferences (homMk (e.map (sliceProj y))) := by
    obtain ⟨f, h₁⟩ : ∃ f : mk (S a) ⟶ mk y, HasDifferences f := by
      obtain ⟨_, hG⟩ := hS a
      exact ⟨1, hasDifferences_of_mul_comp hG⟩
    generalize S a = x at f h₁
    obtain ⟨f, rfl⟩ : ∃ e : Edge x y, homMk e = f := exists_edge_of_homotopyCategory_hom f
    obtain ⟨t, rfl, rfl⟩ := exists_structEdge_eq f
    obtain ⟨e, -⟩ : ∃ e : Edge t z, homMk e = k.from _ :=
      exists_edge_of_homotopyCategory_hom (x := mk t) (y := mk z) _
    refine ⟨t, e, rfl, HasDifferences.of_comp_iso (homMk (structEdge y z)) ?_⟩
    rwa [overEdge_comp_homMk]
  choose t e ht he using hstart
  -- The tower of suspensions.
  let X := {p : Σ t : (sliceOver y) _⦋0⦌, Edge t z //
    IsCompactObject.{w, u} ((sliceProj y).app (op ⦋0⦌) p.1) ∧
      HasDifferences (homMk (p.2.map (sliceProj y)))}
  have hnext (p : X) : ∃ (p' : X) (s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C)
      (i j : Edge ((sliceProj y).app (op ⦋0⦌) z) ((sliceProj y).app (op ⦋0⦌) p'.1.1)),
      IsPushoutSquare s ∧ IsSquareWithSides s (p.1.2.map (sliceProj y))
        (p.1.2.map (sliceProj y)) i j := by
    obtain ⟨⟨t, e⟩, ht, he⟩ := p
    obtain ⟨t', e', s, i, j, hs, h, he'⟩ := exists_next hC hC' hz' e
    have hc := isCompactObject_of_isInitial ht.1 hzy
    exact ⟨⟨⟨t', e'⟩, isCompactObject_of_isPushoutSquare hs h ht hc hc, he'⟩, s, i, j, hs, h⟩
  choose next s i j hs h using hnext
  let p (a : A) (n : ℕ) : X :=
    n.rec ⟨⟨t a, e a⟩, by dsimp only; rw [ht a]; exact hS' a, he a⟩ fun _ q ↦ next q
  exact ⟨(sliceProj y).app (op ⦋0⦌) z, fun q ↦ (sliceProj y).app (op ⦋0⦌) (p q.1 q.2).1.1,
    fun q ↦ (p q.1 q.2).1.2.map (sliceProj y), hzy, ht, fun q ↦ (p q.1 q.2).2.1,
    fun q ↦ (p q.1 q.2).2.2, fun a n ↦ ⟨s _, i _, j _, hs (p a n), h (p a n)⟩⟩

end HigherAlgebra.BrownRepresentability
