module

public import HigherAlgebra.Stable.FiberSequences
public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherAlgebra.Limits.LocalColimits
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Limits.PushoutLocality
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Pointed.FiberUniqueness
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Stable.CofiberFunctor
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.FullSubcategory
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.RepresentedConeLocality
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter7.ClosedComplementLocality
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# Stable subcategories with localized cofibers

Let `C` be a stable quasicategory and let `P` be a class of objects of `C`. If `P` is closed under
cofibers and fibers, then the full subcategory on `P` is stable. We prove a more general criterion.
The cofiber `w` of a map between objects of `P` need not be in `P`, but there is a map `w ⟶ w'` with
`w'` in `P` whose fiber is in a second class `N`. In the same way the fiber `x` of a map between
objects of `P` has a map `x' ⟶ x` with `x'` in `P` whose cofiber is in `N`. The mapping spaces
between objects of `N` and objects of `P` are contractible in both directions.

The objects of `P` are then local for `w ⟶ w'`. Replacing `w` by `w'` in a cofiber sequence of `C`
gives a pushout square in the full subcategory. The fiber of `C` for the map to `w'` differs from
the first term of the sequence by an object of `N`, and this shows that the same square is a
pullback square in the full subcategory. The statement about fibers follows by passing to the
opposite quasicategory. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open HigherToposTheory.SliceClassification (areHomotopic_of_comp_fullSubcategory_ι)
open HigherToposTheory.PointwiseKanExtension (fullSubcategoryOppositeIso
  fullSubcategoryOppositeIso_hom_ι oppositeObjectProperty oppositeObjectProperty_mk)
open LeanFormalizations.Quasicategories (IsZero IsPointed arrowEndpoint leftMappingSpace)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-- If the mapping space from the first term of a fiber sequence to `z` is contractible, then the
maps to `z` invert the second edge of the sequence. -/
private theorem isEquivalenceEdge_representedEdge_squareRightEdge (hC : IsStable C) {z : C _⦋0⦌}
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsFiberSequence σ) {m : C _⦋0⦌}
    (i : Nonempty (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ≅ mk m))
    (hm : IsWeaklyContractible (leftMappingSpace m z)) :
    IsEquivalenceEdge (representedEdge z (squareRightEdge σ)) := by
  obtain ⟨τ, hτ, hστ, h⟩ := exists_areHomotopic_replace_vertex
    (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})))
    (v := squareShapeVertex 0 0) (fun x hx ↦ by
      have : (1 : Fin 2) = 0 := SSet.stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.fst hx)
      exact absurd this (by decide)) σ i
  replace hσ := (isFiberSequence_iff_of_areHomotopic h).1 hσ
  obtain ⟨_, xb, _, _, hs⟩ := exists_isSquareWithSides τ
  have key := isIso_nativePrecomposition_of_isWeaklyContractible (z := z) xb (hτ ▸ hm)
    ((isInitial_iff_isWeaklyContractible_leftMappingSpace _).1 hσ.1.1 z)
  rw [hs.top] at key
  rw [← isIso_nativePrecomposition_iff_representedEdge]
  have hστ : squareRightEdge τ = squareRightEdge σ := hστ
  exact hστ ▸ ((hC.isFiberSequence_iff_isCofiberSequence τ).1 hσ).2.isIso_nativePrecomposition
    (hC.admitsFiniteColimits (Λ[2, 0] : SSet.{u})) z key

/-- The last term of a fiber sequence is determined by the first edge. -/
private theorem HasFiberSequence.nonempty_iso_right (hC : IsStable C) {a x b b' : C _⦋0⦌}
    {f : Edge a x} {g : Edge x b} {g' : Edge x b'} (h : HasFiberSequence f g)
    (h' : HasFiberSequence f g') : Nonempty (mk b ≅ mk b') := by
  obtain ⟨σ, o, p, q, hσ, hs⟩ := h
  obtain ⟨τ, o', p', q', hτ, ht⟩ := h'
  have := ((hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ).nonempty_iso
    ((hC.isFiberSequence_iff_isCofiberSequence τ).1 hτ) (hs.left.symm.trans ht.left)
  rwa [hs.corners.2.2.2, ht.corners.2.2.2] at this

/-- The arrow `f` has a cofiber with the property `R`. -/
private def CofiberHas (R : C _⦋0⦌ → Prop) (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  ∃ (a b m : C _⦋0⦌) (e : Edge a b) (g : Edge b m),
    SSet.yonedaEquiv.symm e.edge = f ∧ HasFiberSequence e g ∧ R m

omit [C.Quasicategory] in
private theorem arrowVertex_eq (f : (Δ[1] : SSet.{u}) ⟶ C) :
    arrowVertex f = SSet.functionSpaceVertexEquiv _ C f := by
  rfl

/-- Let `c` be a pushout square of arrows. If the arrows at the vertices 01 and 10 have zero
cofibers and the mapping space from the cofiber of the arrow at 00 to `z` is contractible, then the
maps to `z` invert the arrow at 11. -/
private theorem isEquivalenceEdge_representedEdge_of_isPushoutSquare (hC : IsStable C)
    {c : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C} (hc : IsPushoutSquare c)
    {z : C _⦋0⦌}
    (h₀₀ : CofiberHas (fun m ↦ IsWeaklyContractible (leftMappingSpace m z))
      (edgeOfArrowVertex (c.app (op ⦋0⦌) (squareShapeVertex 0 0))))
    (h₀₁ : CofiberHas (IsZero C) (edgeOfArrowVertex (c.app (op ⦋0⦌) (squareShapeVertex 0 1))))
    (h₁₀ : CofiberHas (IsZero C) (edgeOfArrowVertex (c.app (op ⦋0⦌) (squareShapeVertex 1 0)))) :
    IsEquivalenceEdge (representedEdge z
      (edgeOfArrowVertex (c.app (op ⦋0⦌) (squareShapeVertex 1 1)))) := by
  obtain ⟨K, hK, hK'⟩ := hC.exists_cofiberFunctor
  have hF := hC.functorCategory (Δ[1] : SSet.{u})
  have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hv (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) {a b : C _⦋0⦌} {e : Edge a b}
      (he : SSet.yonedaEquiv.symm e.edge = edgeOfArrowVertex v) :
      ∃ g : Edge b (K.app (op ⦋0⦌) v), HasFiberSequence e g := by
    have := hK' e
    rwa [he, ← arrowVertex_eq, arrowVertex_edgeOfArrowVertex] at this
  have key (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) {R : C _⦋0⦌ → Prop}
      (h : CofiberHas R (edgeOfArrowVertex v)) :
      ∃ m, R m ∧ Nonempty (mk (K.app (op ⦋0⦌) v) ≅ mk m) := by
    obtain ⟨a, b, m, e, g, he, hg, hm⟩ := h
    obtain ⟨g', hg'⟩ := hv v he
    exact ⟨m, hm, hg'.nonempty_iso_right hC hg⟩
  obtain ⟨m, hm, i⟩ := key _ h₀₀
  obtain ⟨m₁, hm₁, i₁⟩ := key _ h₀₁
  obtain ⟨m₂, hm₂, i₂⟩ := key _ h₁₀
  have hs : IsSuspension (K.app (op ⦋0⦌) (c.app (op ⦋0⦌) (squareShapeVertex 0 0)))
      (K.app (op ⦋0⦌) (c.app (op ⦋0⦌) (squareShapeVertex 1 1))) :=
    ⟨c ≫ K, ⟨isZero_of_nonempty_iso hm₁ ⟨i₁.some.symm⟩, hK.isPushoutSquare_comp hF hC hc⟩,
      isZero_of_nonempty_iso hm₂ ⟨i₂.some.symm⟩, rfl, rfl⟩
  have he : SSet.yonedaEquiv.symm
      (arrowVertexEdge (c.app (op ⦋0⦌) (squareShapeVertex 1 1))).edge =
        edgeOfArrowVertex (c.app (op ⦋0⦌) (squareShapeVertex 1 1)) := Equiv.symm_apply_apply _ _
  obtain ⟨g, hg⟩ := hv _ he
  obtain ⟨d, k, ⟨σ, o, p, q, hσ, hs'⟩, hd⟩ := hg.exists_rotate_back hC
  obtain ⟨j⟩ := hd.nonempty_iso_left hC hs (Iso.refl _)
  have := isEquivalenceEdge_representedEdge_squareRightEdge hC hσ (z := z)
    (hs'.corners.1 ▸ ⟨j ≪≫ i.some⟩) hm
  exact (congrArg (fun f ↦ IsEquivalenceEdge (representedEdge z f))
    (hs'.bottom.symm.trans he)).mp this

omit [C.Quasicategory] in
private theorem edgeOfArrowVertex_curry {T : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⊗ T ⟶ C)
    (x : T _⦋0⦌) :
    edgeOfArrowVertex ((curry f).app (op ⦋0⦌) x) = lift (𝟙 _) (SSet.const x) ≫ f := by
  unfold edgeOfArrowVertex
  rw [show SSet.yonedaEquiv.symm ((curry f).app (op ⦋0⦌) x) = SSet.const x ≫ curry f by
    rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero], uncurry_natural_left,
    uncurry_curry, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, SSet.comp_const]

/-- Every vertex of `Δ¹ × Δ¹` other than the last one lies in the base of the pushout cone. -/
private theorem exists_horn_vertex {i j : Fin 2} (h : (i, j) ≠ (1, 1)) :
    ∃ k : (Λ[2, 0] : SSet.{u}) _⦋0⦌, horn20RightConeIsoSquare.hom.app (op ⦋0⦌)
      ((simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0]).app (op ⦋0⦌) k) = squareShapeVertex i j := by
  let w := horn20RightConeIsoSquare.inv.app (op ⦋0⦌) (squareShapeVertex.{u} i j)
  have hw : horn20RightConeIsoSquare.hom.app (op ⦋0⦌) w = squareShapeVertex i j :=
    ConcreteCategory.congr_hom (congr_app horn20RightConeIsoSquare.inv_hom_id (op ⦋0⦌)) _
  rcases simplicialJoin_vertex_mem_range _ _ w with ⟨k, hk⟩ | ⟨y, hy⟩
  · exact ⟨k, (congrArg _ hk).trans hw⟩
  · have hy : simplicialRightConeVertex _ = w :=
      (congrArg _ (SSet.stdSimplex.obj₀Equiv.injective
        (Subsingleton.elim (α := Fin 1) _ _))).trans hy
    have h₁ := LocalMorphismClasses.horn20RightConeIsoSquare_vertex.{u}.symm.trans
      ((congrArg _ hy).trans hw)
    have hi : i = 1 := SSet.stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.fst h₁).symm
    have hj : j = 1 := SSet.stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.snd h₁).symm
    exact absurd (Prod.ext hi hj) h

/-- Let `w` be a map between two squares, in either direction. -/
private theorem isPushoutSquare_fullSubcategory (hC : IsStable C)
    {P : ObjectProperty C.HomotopyCategory} {i j : Fin 2} (hij : i ≠ j)
    (w : (Δ[1] : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C)
    {r : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (fullSubcategory C P : SSet.{u})}
    (hr : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ w =
      r ≫ (fullSubcategory C P).ι)
    (hw : IsPushoutSquare (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ w))
    (h₀₀ : CofiberHas (fun m ↦ ∀ z, P (mk z) → IsWeaklyContractible (leftMappingSpace m z))
      (lift (𝟙 _) (SSet.const (squareShapeVertex 0 0)) ≫ w))
    (h₀₁ : CofiberHas (IsZero C) (lift (𝟙 _) (SSet.const (squareShapeVertex 0 1)) ≫ w))
    (h₁₀ : CofiberHas (IsZero C) (lift (𝟙 _) (SSet.const (squareShapeVertex 1 0)) ≫ w))
    (h₁₁ : lift (𝟙 _) (SSet.const (squareShapeVertex 1 1)) ≫ w ∈ arrowsInvertedBy P) :
    IsPushoutSquare r := by
  have hv (c : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
      (horn20RightConeIsoSquare.hom ≫ c).app (op ⦋0⦌) (simplicialRightConeVertex _) =
        c.app (op ⦋0⦌) (squareShapeVertex 1 1) :=
    congrArg (c.app (op ⦋0⦌)) LocalMorphismClasses.horn20RightConeIsoSquare_vertex
  refine isColimitDiagram_fullSubcategory_of_arrowsInvertedBy hij
    (horn20RightConeIsoSquare.hom ≫ curry w) (hC.admitsFiniteColimits (Λ[2, 0] : SSet.{u}))
    ?_ ?_ ?_ fun c hc hc' ↦ ?_
  · exact congrArg (horn20RightConeIsoSquare.hom ≫ ·)
      ((LeanFormalizations.Quasicategories.curry_arrowEndpoint i w).trans hr)
  · refine (congrArg IsColimitDiagram (congrArg (horn20RightConeIsoSquare.hom ≫ ·)
      (LeanFormalizations.Quasicategories.curry_arrowEndpoint j w))).mpr hw
  · exact (congrArg (· ∈ arrowsInvertedBy P)
      ((congrArg edgeOfArrowVertex (hv _)).trans (edgeOfArrowVertex_curry w _))).mpr h₁₁
  · obtain ⟨c, rfl⟩ : ∃ c', horn20RightConeIsoSquare.hom ≫ c' = c :=
      ⟨horn20RightConeIsoSquare.inv ≫ c, Iso.hom_inv_id_assoc _ _⟩
    refine (congrArg (fun v ↦ edgeOfArrowVertex v ∈ arrowsInvertedBy P) (hv c)).mpr ?_
    have h (a b : Fin 2) (hab : (a, b) ≠ (1, 1)) :
        edgeOfArrowVertex (c.app (op ⦋0⦌) (squareShapeVertex a b)) =
          lift (𝟙 _) (SSet.const (squareShapeVertex a b)) ≫ w := by
      obtain ⟨k, hk⟩ := exists_horn_vertex hab
      rw [← edgeOfArrowVertex_curry, ← hk]
      exact congrArg edgeOfArrowVertex (ConcreteCategory.congr_hom (congr_app hc (op ⦋0⦌)) k)
    intro z hz
    refine isEquivalenceEdge_representedEdge_of_isPushoutSquare hC hc' ?_ ?_ ?_
    · rw [h 0 0 (by decide)]
      obtain ⟨a, b, m, e, g, he, hg, hm⟩ := h₀₀
      exact ⟨a, b, m, e, g, he, hg, hm z hz⟩
    · rwa [h 0 1 (by decide)]
    · rwa [h 1 0 (by decide)]

/-- Let `C` have pushouts, and let `w` be a map between two squares, in either direction. Suppose
that one of them is a pushout square, that the other one lies in the full subcategory on `P`, and
that the maps to the objects of `P` invert the four components of `w`. Then the second square is a
pushout square in the full subcategory. -/
theorem isPushoutSquare_fullSubcategory_of_arrowsInvertedBy
    (hC : ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ C,
      simplicialRightConeDiagram.app _ ≫ c = d ∧ IsColimitDiagram c)
    {P : ObjectProperty C.HomotopyCategory} {i j : Fin 2} (hij : i ≠ j)
    (w : (Δ[1] : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C)
    {r : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (fullSubcategory C P : SSet.{u})}
    (hr : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ w =
      r ≫ (fullSubcategory C P).ι)
    (hw : IsPushoutSquare (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ w))
    (h : ∀ x, lift (𝟙 _) (SSet.const x) ≫ w ∈ arrowsInvertedBy P) : IsPushoutSquare r := by
  have hv (x) : edgeOfArrowVertex ((curry w).app (op ⦋0⦌) x) ∈ arrowsInvertedBy P := by
    rw [edgeOfArrowVertex_curry]
    exact h x
  refine isColimitDiagram_fullSubcategory_of_arrowsInvertedBy hij
    (horn20RightConeIsoSquare.hom ≫ curry w) hC ?_ ?_ (hv _) fun c hc hc' z hz ↦ ?_
  · exact congrArg (horn20RightConeIsoSquare.hom ≫ ·)
      ((LeanFormalizations.Quasicategories.curry_arrowEndpoint i w).trans hr)
  · refine (congrArg IsColimitDiagram (congrArg (horn20RightConeIsoSquare.hom ≫ ·)
      (LeanFormalizations.Quasicategories.curry_arrowEndpoint j w))).mpr hw
  · refine representedEquivalences_apex_of_endpointLimits z c (fun i ↦
      isLimitDiagram_representedCocone z ?_) fun x ↦ ?_
    · rw [arrowEndpoint_eq_evalAtVertex]
      exact (isColimitDiagram_functorSimplicialSet_iff c fun _ ↦ hC _).1 hc' _
    · rw [hc]
      exact hv _ z hz

/-- If the mapping spaces from the first term of a fiber sequence to the objects of `P` are
contractible, then the maps to these objects invert the second edge of the sequence. -/
theorem HasFiberSequence.mem_arrowsInvertedBy (hC : IsStable C)
    {P : ObjectProperty C.HomotopyCategory} {a x b : C _⦋0⦌} {f : Edge a x} {g : Edge x b}
    (h : HasFiberSequence f g)
    (ha : ∀ z, P (mk z) → IsWeaklyContractible (leftMappingSpace a z)) :
    SSet.yonedaEquiv.symm g.edge ∈ arrowsInvertedBy P := by
  intro z hz
  obtain ⟨σ, o, p, q, hσ, hs⟩ := h
  have := isEquivalenceEdge_representedEdge_squareRightEdge hC hσ (z := z)
    (hs.corners.1 ▸ ⟨Iso.refl _⟩) (ha z hz)
  exact hs.bottom ▸ this

/-- Let `σ` be a square and `g` an edge out of its last vertex. There is a map from `σ` to a square
with the same other vertices, which is constant at these vertices and is `g` at the last one. -/
private theorem exists_cube (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) {w' : C _⦋0⦌}
    (g : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) w') :
    ∃ w : (Δ[1] : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C,
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ w = σ ∧
      lift (𝟙 _) (SSet.const (squareShapeVertex 1 1)) ≫ w = SSet.yonedaEquiv.symm g.edge ∧
      ∀ a b, (a, b) ≠ (1, 1) → lift (𝟙 _) (SSet.const (squareShapeVertex a b)) ≫ w =
        SSet.const (σ.app (op ⦋0⦌) (squareShapeVertex a b)) := by
  obtain ⟨xa, xb, ac, bc, hσ⟩ := exists_isSquareWithSides σ
  obtain ⟨r, hr⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (homMk ac ≫ homMk g)
  obtain ⟨s, hs⟩ := SliceClassification.exists_square_of_comp_eq ac (Edge.id _) g r
    (by rw [SSet.HomotopyCategory.homMk_id, Category.id_comp]; exact hr.symm)
  have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let v (f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i : Fin 2) : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ :=
    (curry f).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i)
  have hv : v ((β_ _ _).hom ≫ σ) 1 = v s 0 := by
    rw [← arrowVertex_edgeOfArrowVertex (v _ 1), ← arrowVertex_edgeOfArrowVertex (v s 0)]
    exact congrArg arrowVertex ((edgeOfArrowVertex_curry _ _).trans
      ((hσ.bottom.symm.trans hs.left).trans (edgeOfArrowVertex_curry _ _).symm))
  obtain ⟨e, he⟩ := exists_edge_yonedaEquiv_symm (curry ((β_ _ _).hom ≫ σ))
    (a := v ((β_ _ _).hom ≫ σ) 0) (b := v s 0) rfl hv
  obtain ⟨k, hk⟩ := exists_edge_yonedaEquiv_symm (curry s) (a := v s 0) (b := v s 1) rfl rfl
  obtain ⟨ρ, hρ⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (homMk e ≫ homMk k)
  obtain ⟨q, hq⟩ := SliceClassification.exists_square_of_comp_eq e (Edge.id _) k ρ
    (by rw [SSet.HomotopyCategory.homMk_id, Category.id_comp]; exact hρ.symm)
  let w : (Δ[1] : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C :=
    lift (snd _ _ ≫ snd _ _) (lift (snd _ _ ≫ fst _ _) (fst _ _)) ≫ uncurry q
  have h (a b : Fin 2) : lift (𝟙 _) (SSet.const (squareShapeVertex a b)) ≫ w =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm b)) (𝟙 _) ≫
        uncurry (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm a)) (𝟙 _) ≫ q) := by
    rw [uncurry_natural_left]
    rfl
  refine ⟨w, ?_, ?_, fun a b hab ↦ ?_⟩
  · have : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ w =
        (β_ _ _).hom ≫
          uncurry (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ q) := by
      rw [uncurry_natural_left]
      rfl
    rw [this, ← hq.left, he, uncurry_curry]
    rfl
  · rw [h, ← hq.bottom, hk, uncurry_curry, hs.bottom]
  · rw [h]
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · rw [← hq.top, yonedaEquiv_symm_id_edge, ← SSet.const_comp, uncurry_natural_left,
        uncurry_curry]
      have hb : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm b)) (𝟙 _) ≫
          (Δ[1] : SSet.{u}) ◁ SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ (β_ _ _).hom =
            (SSet.const (squareShapeVertex 0 b) : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) := rfl
      rw [reassoc_of% hb, SSet.const_comp]
    · obtain rfl : b = 0 := by
        by_contra hb
        exact hab (by rw [show b = 1 by omega])
      rw [← hq.bottom, hk, uncurry_curry, ← hs.top, yonedaEquiv_symm_id_edge]

/-- The opposite of a map between squares. -/
private noncomputable def oppositeCube (w : (Δ[1] : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C) :
    (Δ[1] : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C.op :=
  ((SSet.stdSimplex.opIso ⦋1⦌).inv ⊗ₘ ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ squareOpIso.inv)) ≫
    (Functor.Monoidal.μIso SSet.opFunctor _ _).hom ≫ SSet.opFunctor.map w

omit [C.Quasicategory] in
private theorem oppositeEdge_const (x : C _⦋0⦌) :
    oppositeEdge (SSet.const x) = SSet.const (SSet.opObjEquiv.symm x) := by
  have h : SSet.opFunctor.map (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C) =
      SSet.const (SSet.opObjEquiv.symm x) := rfl
  rw [oppositeEdge, h, SSet.comp_const]

omit [C.Quasicategory] in
private theorem yonedaEquiv_symm_opEdge {x y : C _⦋0⦌} (e : Edge x y) :
    SSet.yonedaEquiv.symm (opEdge e).edge = oppositeEdge (SSet.yonedaEquiv.symm e.edge) :=
  (SSet.yonedaEquiv.injective rfl)

private theorem opIso_inv_vertex (i : Fin 2) :
    (SSet.stdSimplex.opIso.{u} ⦋1⦌).inv.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) =
      SSet.opObjEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm i.rev) := by
  apply SSet.opObjEquiv.injective
  rw [SSet.stdSimplex.opIso_inv_app_hom_apply, Equiv.apply_symm_apply]
  apply SSet.stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  fin_cases i <;> rfl

omit [C.Quasicategory] in
private theorem lift_oppositeCube_left (w : (Δ[1] : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C) (i : Fin 2) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ oppositeCube w =
      oppositeSquare (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i.rev)) (𝟙 _) ≫ w) := by
  let g := (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ squareOpIso.inv
  have h : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
      ((SSet.stdSimplex.opIso.{u} ⦋1⦌).inv ⊗ₘ g) =
        lift (SSet.const (SSet.opObjEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm i.rev))) g := by
    rw [CartesianMonoidalCategory.lift_map, SSet.const_comp, opIso_inv_vertex, Category.id_comp]
  rw [oppositeCube, reassoc_of% h]
  rfl

omit [C.Quasicategory] in
private theorem lift_oppositeCube_right (w : (Δ[1] : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C)
    (a b : Fin 2) :
    lift (𝟙 _) (SSet.const (squareShapeVertex a b)) ≫ oppositeCube w =
      oppositeEdge (lift (𝟙 _) (SSet.const (squareShapeVertex b.rev a.rev)) ≫ w) := by
  let g := (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ squareOpIso.inv
  have hg : g.app (op ⦋0⦌) (squareShapeVertex a b) =
      SSet.opObjEquiv.symm (squareShapeVertex b.rev a.rev) :=
    Prod.ext (opIso_inv_vertex b) (opIso_inv_vertex a)
  have h : lift (𝟙 _) (SSet.const (squareShapeVertex a b)) ≫
      ((SSet.stdSimplex.opIso.{u} ⦋1⦌).inv ⊗ₘ g) = lift (SSet.stdSimplex.opIso.{u} ⦋1⦌).inv
        (SSet.const (SSet.opObjEquiv.symm (squareShapeVertex b.rev a.rev))) := by
    rw [CartesianMonoidalCategory.lift_map, SSet.const_comp, hg, Category.id_comp]
  rw [oppositeCube, reassoc_of% h]
  rfl

/-- The cofiber of an identity is a zero object. -/
private theorem cofiberHas_const (hC : IsStable C) (x : C _⦋0⦌) :
    CofiberHas (IsZero C) (SSet.const x) := by
  obtain ⟨z, hz⟩ := hC.1
  obtain ⟨g⟩ := nonempty_edge_of_isZero_right hz x
  obtain ⟨t, ht⟩ := SliceClassification.exists_square_of_comp_eq g (Edge.id x) (Edge.id z) g
    (by simp only [SSet.HomotopyCategory.homMk_id, Category.id_comp, Category.comp_id])
  refine ⟨x, x, z, Edge.id x, g, yonedaEquiv_symm_id_edge x, ⟨_, z, g, Edge.id z,
    ⟨?_, (isPullbackSquare_swap t).2 (ht.isPullbackSquare_of_isIso ?_ ?_)⟩, ht.swap⟩, hz⟩
  · exact ht.swap.corners.2.2.1 ▸ hz
  all_goals rw [SSet.HomotopyCategory.homMk_id]; infer_instance

omit [C.Quasicategory] in
private theorem lift_app_vertex {X : SSet.{u}} (w : (Δ[1] : SSet.{u}) ⊗ X ⟶ C) (x : X _⦋0⦌)
    (i : (Δ[1] : SSet.{u}) _⦋0⦌) : (lift (SSet.const i) (𝟙 _) ≫ w).app (op ⦋0⦌) x =
      (lift (𝟙 _) (SSet.const x) ≫ w).app (op ⦋0⦌) i :=
  congrArg (w.app (op ⦋0⦌)) (Prod.ext (const_app_zero_vertex i x) (const_app_zero_vertex x i).symm)

omit [C.Quasicategory] in
/-- Contractibility of mapping spaces in the opposite quasicategory. -/
theorem isWeaklyContractible_leftMappingSpace_op_iff [C.op.Quasicategory] (x y : C _⦋0⦌) :
    IsWeaklyContractible (leftMappingSpace (X := C.op) (SSet.opObjEquiv.symm y)
      (SSet.opObjEquiv.symm x)) ↔ IsWeaklyContractible (leftMappingSpace x y) :=
  (ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace _ _).trans
    ((isWeaklyContractible_iff_of_iso
      (LeanFormalizations.Quasicategories.leftMappingSpaceOpIso x y)).symm.trans
        (isWeaklyContractible_op_iff _))

/-- If a map between squares is constant at the vertices 00 and 10, then the top edges of the two
squares are homotopic. -/
theorem areHomotopic_squareTopEdge (w : (Δ[1] : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C)
    {x y : C _⦋0⦌} (h₀ : lift (𝟙 _) (SSet.const (squareShapeVertex 0 0)) ≫ w = SSet.const x)
    (h₁ : lift (𝟙 _) (SSet.const (squareShapeVertex 1 0)) ≫ w = SSet.const y) :
    AreHomotopic
      (squareTopEdge (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ w))
      (squareTopEdge (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ w)) := by
  let l : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) :=
    lift (fst _ _) (lift (snd _ _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)))
  have hl (i : Fin 2) : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ l =
      lift (𝟙 _) (SSet.const (squareShapeVertex i 0)) := by
    rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_snd, SSet.comp_const]
    rfl
  have hl' (i : Fin 2) : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ l =
      SSet.ι₀ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) := by
    rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_snd, SSet.comp_const,
      CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
    rfl
  obtain ⟨xa, xb, ac, bc, hu⟩ := exists_isSquareWithSides (l ≫ w)
  have hi {a b z : C _⦋0⦌} (e : Edge a b) (he : SSet.yonedaEquiv.symm e.edge = SSet.const z) :
      IsIso (homMk e) := by
    refine isIso_homMk_of_edge_eq (Edge.id z) e ?_
      (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
    exact SSet.yonedaEquiv.symm.injective ((yonedaEquiv_symm_id_edge _).trans he.symm)
  have := hi xa (hu.left.trans (by rw [reassoc_of% hl 0, h₀]))
  have := hi bc (hu.right.trans (by rw [reassoc_of% hl 1, h₁]))
  have h := areHomotopic_of_commSq (asIso (homMk xa)) (asIso (homMk bc)) hu.homMk_comp_eq.symm
  rw [hu.top, hu.bottom, reassoc_of% hl' 0, reassoc_of% hl' 1] at h
  exact h

/-- Let `σ` be a cofiber sequence `x ⟶ y ⟶ w` in which `x` and `y` are in `P`, and let
`n ⟶ w ⟶ w'` be a fiber sequence such that `w'` is in `P` and the mapping spaces from `n` to the
objects of `P` are contractible. Replacing `w` by `w'` in `σ` gives a pushout square in the full
subcategory. -/
theorem exists_cube_isPushoutSquare (hC : IsStable C)
    {P : ObjectProperty C.HomotopyCategory}
    (hz : ∀ z, IsZero C z → P (mk z)) {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : IsCofiberSequence σ) {n w' : C _⦋0⦌}
    {k : Edge n (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))}
    {g : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) w'} (hkg : HasFiberSequence k g)
    (hP : ∀ i, P (mk (σ.app (op ⦋0⦌) (squareShapeVertex i 0)))) (hw' : P (mk w'))
    (hn : ∀ z, P (mk z) → IsWeaklyContractible (leftMappingSpace n z)) :
    ∃ (w : (Δ[1] : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C)
      (ρ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (fullSubcategory C P : SSet.{u})),
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ w = σ ∧
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ w =
        ρ ≫ (fullSubcategory C P).ι ∧
      lift (𝟙 _) (SSet.const (squareShapeVertex 1 1)) ≫ w = SSet.yonedaEquiv.symm g.edge ∧
      (∀ a b, (a, b) ≠ (1, 1) → lift (𝟙 _) (SSet.const (squareShapeVertex a b)) ≫ w =
        SSet.const (σ.app (op ⦋0⦌) (squareShapeVertex a b))) ∧
      (∀ a b, (a, b) ≠ (1, 1) → (ρ.app (op ⦋0⦌) (squareShapeVertex a b)).1 =
        σ.app (op ⦋0⦌) (squareShapeVertex a b)) ∧
      (ρ.app (op ⦋0⦌) (squareShapeVertex 1 1)).1 = w' ∧ IsCofiberSequence ρ := by
  obtain ⟨w, hw₀, hw₁, hw⟩ := exists_cube σ g
  let τ := lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ w
  have hτ (a b : Fin 2) (hab : (a, b) ≠ (1, 1)) : τ.app (op ⦋0⦌) (squareShapeVertex a b) =
      σ.app (op ⦋0⦌) (squareShapeVertex a b) :=
    (lift_app_vertex w _ _).trans ((ConcreteCategory.congr_hom (congr_app (hw a b hab) (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.symm 1)).trans (const_app_zero_vertex _ _))
  have hτ' : τ.app (op ⦋0⦌) (squareShapeVertex 1 1) = w' := by
    refine (lift_app_vertex w _ _).trans ((ConcreteCategory.congr_hom (congr_app hw₁ (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.symm 1)).trans ?_)
    have := g.δ_zero_yonedaEquiv_symm
    rw [SSet.stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_symm_zero] at this
    have := ConcreteCategory.congr_hom (congr_app this (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.symm 0)
    rwa [const_app_zero_vertex, const_app_zero_vertex] at this
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (fullSubcategory C P : SSet.{u}),
      ρ ≫ (fullSubcategory C P).ι = τ := by
    refine ⟨SSet.Subcomplex.lift τ (range_le_fullSubcategory_of_vertices P τ ?_),
      SSet.Subcomplex.lift_ι _ _⟩
    have h₂ : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rintro ⟨x, y⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective y
    obtain rfl | rfl := h₂ j
    · exact (congrArg (fun v ↦ P (mk v)) (hτ i 0 (by simp))).mpr (hP i)
    · obtain rfl | rfl := h₂ i
      · exact (congrArg (fun v ↦ P (mk v)) (hτ 0 1 (by decide))).mpr (hz _ hσ.1)
      · exact (congrArg (fun v ↦ P (mk v)) hτ').mpr hw'
  have hzero (z : C _⦋0⦌) (hz : IsZero C z) (y : C _⦋0⦌) :
      IsWeaklyContractible (leftMappingSpace z y) :=
    (isInitial_iff_isWeaklyContractible_leftMappingSpace z).1 hz.1 y
  have hρv (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
      (ρ.app (op ⦋0⦌) v).1 = τ.app (op ⦋0⦌) v := by
    have : (ρ ≫ (fullSubcategory C P).ι).app (op ⦋0⦌) v = τ.app (op ⦋0⦌) v :=
      ConcreteCategory.congr_hom (congr_app hρ (op ⦋0⦌)) v
    exact this
  refine ⟨w, ρ, hw₀, hρ.symm, hw₁, hw, fun a b hab ↦ (hρv _).trans (hτ a b hab),
    (hρv _).trans hτ', ?_, ?_⟩
  · refine isZero_of_isZero_fullSubcategory_ι ?_
    exact (congrArg (IsZero C) ((hρv _).trans (hτ 0 1 (by decide)))).mpr hσ.1
  · refine isPushoutSquare_fullSubcategory hC (i := 1) (j := 0) (by decide) w hρ.symm
      (hw₀.symm ▸ hσ.2) ?_ ?_ ?_ ?_
    · rw [hw 0 0 (by decide)]
      obtain ⟨a, b, m, e, g, he, hg, hm⟩ :=
        cofiberHas_const hC (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))
      exact ⟨a, b, m, e, g, he, hg, fun z _ ↦ hzero m hm z⟩
    · rw [hw 0 1 (by decide)]
      exact cofiberHas_const hC _
    · rw [hw 1 0 (by decide)]
      exact cofiberHas_const hC _
    · rw [hw₁]
      exact hkg.mem_arrowsInvertedBy hC hn

/-- Let `w` be a suspension of `x` in a stable quasicategory and let `n ⟶ w ⟶ y` be a fiber
sequence. If `x` and `y` are in the class `P` and the mapping spaces from `n` to the objects of `P`
are contractible, then `y` is a suspension of `x` in the full subcategory on `P`. -/
theorem isSuspension_fullSubcategory (hC : IsStable C) {P : ObjectProperty C.HomotopyCategory}
    (hz : ∀ z, IsZero C z → P (mk z)) {x y : (fullSubcategory C P : SSet.{u}) _⦋0⦌}
    {n w : C _⦋0⦌} (hw : IsSuspension x.1 w) {k : Edge n w} {g : Edge w y.1}
    (hkg : HasFiberSequence k g)
    (hn : ∀ z, P (mk z) → IsWeaklyContractible (leftMappingSpace n z)) : IsSuspension x y := by
  obtain ⟨σ, hσ, h₁₀, h₀₀, rfl⟩ := hw
  have hP (i : Fin 2) : P (mk (σ.app (op ⦋0⦌) (squareShapeVertex i 0))) := by
    fin_cases i
    · exact (congrArg (fun v ↦ P (mk v)) h₀₀).mpr ((mem_fullSubcategory_obj_zero _ _).1 x.2)
    · exact hz _ h₁₀
  obtain ⟨-, ρ, -, -, -, -, hρ, hρ', h⟩ := exists_cube_isPushoutSquare hC hz hσ hkg hP
    ((mem_fullSubcategory_obj_zero _ _).1 y.2) hn
  exact ⟨ρ, h, isZero_of_isZero_fullSubcategory_ι ((congrArg (IsZero C)
    (hρ 1 0 (by decide))).mpr h₁₀), Subtype.ext ((hρ 0 0 (by decide)).trans h₀₀), Subtype.ext hρ'⟩

/-- An edge `f` of the full subcategory on `P` is the first edge of a square that is a pushout
square and a pullback square, if the cofiber `w` of `f` in `C` has a fiber sequence `n ⟶ w ⟶ w'`
such that `w'` is in `P` and the mapping spaces between `n` and the objects of `P` are contractible.
-/
private theorem exists_isPushoutSquare_isPullbackSquare (hC : IsStable C)
    {P : ObjectProperty C.HomotopyCategory} (hz : ∀ z, IsZero C z → P (mk z))
    (f : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}))
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsCofiberSequence σ)
    (hf : squareTopEdge σ = f ≫ (fullSubcategory C P).ι) {n w' : C _⦋0⦌}
    {k : Edge n (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))}
    {g : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) w'} (hkg : HasFiberSequence k g)
    (hw' : P (mk w')) (hn : ∀ z, P (mk z) → IsWeaklyContractible (leftMappingSpace n z))
    (hn' : ∀ z, P (mk z) → IsWeaklyContractible (leftMappingSpace z n)) :
    ∃ ρ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (fullSubcategory C P : SSet.{u}),
      IsZero _ (ρ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare ρ ∧
        IsPullbackSquare ρ ∧ AreHomotopic f (squareTopEdge ρ) := by
  have hP (i : Fin 2) : P (mk (σ.app (op ⦋0⦌) (squareShapeVertex i 0))) := by
    have := ConcreteCategory.congr_hom (congr_app hf (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm i)
    exact this ▸ (mem_fullSubcategory_obj_zero _ _).1 (Subtype.prop _)
  obtain ⟨w, ρ, hw₀, hρ, hw₁, hw, -, -, h₁⟩ := exists_cube_isPushoutSquare hC hz hσ hkg hP hw' hn
  refine ⟨ρ, h₁.1, h₁.2, ?_, ?_⟩
  · let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
    let : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    let : (fullSubcategory C P : SSet.{u}).op.Quasicategory := HigherToposTheory.quasicategory_op
    have hC' := isStable_op_iff.2 hC
    let e := fullSubcategoryOppositeIso P
    have he : e.hom ≫ (fullSubcategory C.op (oppositeObjectProperty P)).ι =
        SSet.opFunctor.map (fullSubcategory C P).ι := fullSubcategoryOppositeIso_hom_ι P
    have h₁ : IsPushoutSquare (oppositeSquare ρ ≫ e.hom) := by
      have hc (a b : Fin 2) (hab : (a, b) ≠ (0, 0)) :
          lift (𝟙 _) (SSet.const (squareShapeVertex a b)) ≫ oppositeCube w =
            SSet.const (SSet.opObjEquiv.symm (σ.app (op ⦋0⦌) (squareShapeVertex b.rev a.rev))) := by
        have h : ∀ a b : Fin 2, (b.rev, a.rev) = (1, 1) → (a, b) = (0, 0) := by decide
        rw [lift_oppositeCube_right, hw _ _ (fun h' ↦ hab (h a b h')),
          oppositeEdge_const]
      refine isPushoutSquare_fullSubcategory hC' (i := 0) (j := 1) (by decide) (oppositeCube w)
        ?_ ?_ ?_ ?_ ?_ ?_
      · rw [lift_oppositeCube_left, Category.assoc, he]
        exact congrArg oppositeSquare hρ
      · rw [lift_oppositeCube_left]
        refine (isPushoutSquare_oppositeSquare_iff _).2 ?_
        exact hw₀.symm ▸ ((hC.isFiberSequence_iff_isCofiberSequence σ).2 hσ).2
      · rw [lift_oppositeCube_right]
        refine ⟨_, _, _, opEdge g, opEdge k, ?_, hkg.op hC, fun z hz ↦ ?_⟩
        · exact (yonedaEquiv_symm_opEdge g).trans (congrArg oppositeEdge hw₁.symm)
        · obtain ⟨z, rfl⟩ := SSet.opObjEquiv.symm.surjective z
          rw [oppositeObjectProperty_mk] at hz
          exact (isWeaklyContractible_leftMappingSpace_op_iff _ _).2 (hn' z hz)
      · rw [hc 0 1 (by decide)]
        exact cofiberHas_const hC' _
      · rw [hc 1 0 (by decide)]
        exact cofiberHas_const hC' _
      · rw [hc 1 1 (by decide)]
        exact fun z _ ↦ representedEdge_of_equivalence z (isEquivalenceEdge_const _)
    refine (isPushoutSquare_oppositeSquare_iff ρ).1 ?_
    exact (isPushoutSquare_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.hom) _).1 h₁
  · refine areHomotopic_of_comp_fullSubcategory_ι ⟨P, rfl⟩ ?_
    have h := areHomotopic_squareTopEdge w (hw 0 0 (by decide)) (hw 1 0 (by decide))
    rw [hw₀, hf] at h
    exact (congrArg (AreHomotopic _) (congrArg squareTopEdge hρ)).mp h

/-- Each edge of the full subcategory is the top edge of a square that is a pushout square and a
pullback square. -/
private theorem exists_square_of_topEdge (hC : IsStable C) {P N : ObjectProperty C.HomotopyCategory}
    (hz : ∀ z, IsZero C z → P (mk z))
    (hNP : ∀ n z, N (mk n) → P (mk z) → IsWeaklyContractible (leftMappingSpace n z))
    (hPN : ∀ n z, N (mk n) → P (mk z) → IsWeaklyContractible (leftMappingSpace z n))
    (hc : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsCofiberSequence σ →
      P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) →
      P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
      ∃ (n w : C _⦋0⦌) (k : Edge n (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))
        (g : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) w),
          HasFiberSequence k g ∧ N (mk n) ∧ P (mk w))
    (f : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u})) :
    ∃ ρ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (fullSubcategory C P : SSet.{u}),
      IsZero _ (ρ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare ρ ∧
        IsPullbackSquare ρ ∧ squareTopEdge ρ = f := by
  have : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨σ, hσ, hf⟩ := hC.hasCofiber (f ≫ (fullSubcategory C P).ι)
  have hP (i : Fin 2) : P (mk (σ.app (op ⦋0⦌) (squareShapeVertex i 0))) := by
    have := ConcreteCategory.congr_hom (congr_app hf (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm i)
    exact this ▸ (mem_fullSubcategory_obj_zero _ _).1 (Subtype.prop _)
  obtain ⟨n, w, k, g, hkg, hn, hw⟩ := hc σ hσ (hP 0) (hP 1)
  obtain ⟨ρ, h₀, h₁, h₂, h⟩ := exists_isPushoutSquare_isPullbackSquare hC hz f hσ hf hkg hw
    (fun z ↦ hNP n z hn) (fun z ↦ hPN n z hn)
  have : Mono (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₀_fst _)
  obtain ⟨ρ', hρ, h'⟩ := exists_areHomotopic_extension SSet.ι₀ ρ h.symm
  exact ⟨ρ', isZero_of_nonempty_iso h₀ (HigherToposTheory.AreHomotopic.iso_app_zero h' _),
    (isPushoutSquare_iff_of_areHomotopic h').1 h₁,
    (isPullbackSquare_iff_of_areHomotopic h').1 h₂, hρ⟩

omit [C.Quasicategory] in
private theorem oppositeSquare_app_one_zero (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (oppositeSquare σ).app (op ⦋0⦌) (squareShapeVertex 1 0) =
      SSet.opObjEquiv.symm (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) := rfl

omit [C.Quasicategory] in
private theorem oppositeSquare_app_zero_zero (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (oppositeSquare σ).app (op ⦋0⦌) (squareShapeVertex 0 0) =
      SSet.opObjEquiv.symm (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) := rfl

omit [C.Quasicategory] in
private theorem oppositeEdge_injective : Function.Injective (oppositeEdge (C := C)) := by
  intro f g h
  have : SSet.opFunctor.{u}.Faithful := SSet.opEquivalence.fullyFaithfulFunctor.faithful
  exact SSet.opFunctor.map_injective ((cancel_epi _).1 h)

/-- **Stability of a full subcategory with localized cofibers.** Let `C` be a stable quasicategory,
`P` a class of objects that contains the zero objects, and `N` a class of objects such that the
mapping spaces between an object of `N` and an object of `P` are contractible in both directions.
Suppose that the cofiber `w` of each edge between objects of `P` has a fiber sequence `n ⟶ w ⟶ w'`,
and the fiber `x` of each such edge a fiber sequence `x' ⟶ x ⟶ n`, with `n` in `N` and `w'` and
`x'` in `P`. Then the full subcategory on `P` is stable. -/
theorem IsStable.fullSubcategory_of_localizedCofibers (hC : IsStable C)
    {P N : ObjectProperty C.HomotopyCategory} (hz : ∀ z, IsZero C z → P (mk z))
    (hNP : ∀ n z, N (mk n) → P (mk z) → IsWeaklyContractible (leftMappingSpace n z))
    (hPN : ∀ n z, N (mk n) → P (mk z) → IsWeaklyContractible (leftMappingSpace z n))
    (hc : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsCofiberSequence σ →
      P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) →
      P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
      ∃ (n w : C _⦋0⦌) (k : Edge n (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))
        (g : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) w),
          HasFiberSequence k g ∧ N (mk n) ∧ P (mk w))
    (hf : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsFiberSequence σ →
      P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
      P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) →
      ∃ (x n : C _⦋0⦌) (k : Edge x (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)))
        (g : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) n),
          HasFiberSequence k g ∧ N (mk n) ∧ P (mk x)) :
    IsStable (HigherToposTheory.fullSubcategory C P : SSet.{u}) := by
  have hQ : (HigherToposTheory.fullSubcategory C P : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  have h₁ := exists_square_of_topEdge hC hz hNP hPN hc
  have h₂ (f : (Δ[1] : SSet.{u}) ⟶ (HigherToposTheory.fullSubcategory C P : SSet.{u})) :
      ∃ ρ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (HigherToposTheory.fullSubcategory C P : SSet.{u}),
        IsZero _ (ρ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare ρ ∧
          IsPullbackSquare ρ ∧ squareRightEdge ρ = f := by
    let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
    let : (HigherToposTheory.fullSubcategory C P : SSet.{u}).op.Quasicategory :=
      HigherToposTheory.quasicategory_op
    let e := fullSubcategoryOppositeIso P
    have key := exists_square_of_topEdge (isStable_op_iff.2 hC)
      (P := oppositeObjectProperty P) (N := oppositeObjectProperty N) ?_ ?_ ?_ ?_
      (oppositeEdge f ≫ e.hom)
    rotate_left
    · intro z h
      obtain ⟨z, rfl⟩ := SSet.opObjEquiv.symm.surjective z
      exact (oppositeObjectProperty_mk _ _).2 (hz z ((isZero_op_iff _).1 h))
    · intro n z hn h
      obtain ⟨z, rfl⟩ := SSet.opObjEquiv.symm.surjective z
      obtain ⟨n, rfl⟩ := SSet.opObjEquiv.symm.surjective n
      rw [oppositeObjectProperty_mk] at hn h
      exact (isWeaklyContractible_leftMappingSpace_op_iff _ _).2 (hPN n z hn h)
    · intro n z hn h
      obtain ⟨z, rfl⟩ := SSet.opObjEquiv.symm.surjective z
      obtain ⟨n, rfl⟩ := SSet.opObjEquiv.symm.surjective n
      rw [oppositeObjectProperty_mk] at hn h
      exact (isWeaklyContractible_leftMappingSpace_op_iff _ _).2 (hNP n z hn h)
    · intro σ hσ h₀ h₁
      obtain ⟨σ, rfl⟩ := oppositeSquare_surjective σ
      obtain ⟨x, n, k, g, hkg, hn, hx⟩ := hf σ ((isCofiberSequence_oppositeSquare_iff σ).1 hσ)
        ((oppositeObjectProperty_mk _ _).1 ((congrArg (fun v ↦ oppositeObjectProperty P (mk v))
          (oppositeSquare_app_one_zero σ)).mp h₁))
        ((oppositeObjectProperty_mk _ _).1 ((congrArg (fun v ↦ oppositeObjectProperty P (mk v))
          (oppositeSquare_app_zero_zero σ)).mp h₀))
      exact ⟨_, _, opEdge g, opEdge k, hkg.op hC, (oppositeObjectProperty_mk _ _).2 hn,
        (oppositeObjectProperty_mk _ _).2 hx⟩
    obtain ⟨τ, h₀, h₁, h₂, hτ⟩ := key
    obtain ⟨ρ, hρ⟩ := oppositeSquare_surjective (τ ≫ e.inv)
    have he := SSet.categoricalEquivalences.of_isIso e.inv
    have hρ' : IsFiberSequence ρ := by
      rw [← isCofiberSequence_oppositeSquare_iff, hρ]
      exact (isCofiberSequence_comp_iff_of_categoricalEquivalences he τ).2 ⟨h₀, h₁⟩
    refine ⟨ρ, hρ'.1, ?_, hρ'.2, oppositeEdge_injective ?_⟩
    · rw [← isPullbackSquare_oppositeSquare_iff, hρ]
      exact (isPullbackSquare_comp_iff_of_categoricalEquivalences he τ).2 h₂
    · rw [← squareTopEdge_oppositeSquare, hρ]
      exact (congrArg (· ≫ e.inv) hτ).trans (by rw [Category.assoc, e.hom_inv_id, Category.comp_id])
  refine ⟨?_, fun f ↦ ⟨?_, ?_⟩, fun σ hσ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · obtain ⟨z, h⟩ := hC.1
    exact ⟨⟨z, (mem_fullSubcategory_obj_zero _ _).2 (hz z h)⟩,
      isZero_of_isZero_fullSubcategory_ι h⟩
  · obtain ⟨ρ, a, b, c, d⟩ := h₂ f
    exact ⟨ρ, ⟨a, c⟩, d⟩
  · obtain ⟨ρ, a, b, c, d⟩ := h₁ f
    exact ⟨ρ, ⟨a, b⟩, d⟩
  · obtain ⟨ρ, a, b, c, d⟩ := h₂ (squareRightEdge σ)
    let : (HigherToposTheory.fullSubcategory C P : SSet.{u}).op.Quasicategory :=
      HigherToposTheory.quasicategory_op
    have := ((isCofiberSequence_oppositeSquare_iff ρ).2 ⟨a, c⟩).areHomotopic
      ((isCofiberSequence_oppositeSquare_iff σ).2 h) (by
        rw [squareTopEdge_oppositeSquare, squareTopEdge_oppositeSquare, d])
    rw [IsCofiberSequence, ← isPullbackSquare_oppositeSquare_iff]
    exact ⟨hσ, (isPullbackSquare_iff_of_areHomotopic this).1
      ((isPullbackSquare_oppositeSquare_iff ρ).2 b)⟩
  · obtain ⟨ρ, a, b, c, d⟩ := h₁ (squareTopEdge σ)
    exact ⟨hσ, (isPullbackSquare_iff_of_areHomotopic
      (IsCofiberSequence.areHomotopic ⟨a, b⟩ h d)).1 c⟩

end HigherAlgebra.Stable
