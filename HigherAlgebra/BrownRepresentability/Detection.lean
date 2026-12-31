module

public import HigherAlgebra.BrownRepresentability.SliceSquares
public import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherAlgebra.Limits.PullbackCancellation
import HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter6.LocalClassesEffectiveEpimorphisms
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.SaturatedPushoutSquares

/-!
# Detecting isomorphisms on generators

Let `C` be a quasicategory with small colimits that is generated under small colimits by a set `A`
of objects. Let `Q` be a class of morphisms of the homotopy category such that each morphism from an
object of `A` lifts along each morphism of `Q`. In general such morphisms are not isomorphisms,
because colimits in `C` are not colimits in the homotopy category. The following extra condition is
enough: if `x ⟶ y` is in `Q`, then so is each diagonal `x ⟶ x ×_y x`
(`IsStableUnderDiagonals`). The result is `isIso_of_isStableUnderDiagonals`.

The proof uses the class of all objects `V` such that each morphism from `V` lifts along each
morphism of `Q`. It is closed under coproducts. For a pushout, two lifts on the middle objects may
differ on the first object. This difference is a map to `x ×_y x`, and it is removed by a lift along
the diagonal. By `GeneratesUnderSmallColimits.induction` the class then contains all objects, and a
morphism along which all morphisms lift has an inverse, again because of the diagonal.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherAlgebra.Limits (exists_isSquareWithSides)
open HigherToposTheory.SliceClassification (sliceOver sliceProj structEdge)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open LeanFormalizations.Quasicategories (IsInitial exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial CategoryTheory.Prod

universe u w

namespace HigherAlgebra.BrownRepresentability

variable {C : SSet.{w}} [C.Quasicategory]

/-! ### Induction over small colimits -/

omit [C.Quasicategory] in
private theorem prop_of_isColimitDiagram_horn {P : ObjectProperty C.HomotopyCategory}
    (hPush : ∀ s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C, IsPushoutSquare s →
      P (mk (s.app (op ⦋0⦌) (squareShapeVertex 0 0))) →
      P (mk (s.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
      P (mk (s.app (op ⦋0⦌) (squareShapeVertex 0 1))) →
      P (mk (s.app (op ⦋0⦌) (squareShapeVertex 1 1)))) :
    StableUnderColimitsOfShape P (Λ[2, 0] : SSet.{w}) := by
  rw [LocalMorphismClasses.stableUnderColimitsOfShape_iff_cones]
  intro c hc h
  let s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C := horn20RightConeIsoSquare.inv ≫ c
  have hsc : horn20RightConeIsoSquare.hom ≫ s = c := Iso.hom_inv_id_assoc _ _
  have h₁ : horn₂₀.ι₀₁ ≫ simplicialJoinInl _ _ ≫ c = LocalMorphismClasses.squareHorizontal 0 ≫ s :=
    (congrArg (fun f ↦ horn₂₀.ι₀₁ ≫ simplicialJoinInl _ _ ≫ f) hsc.symm).trans
      (congrArg (· ≫ s) LocalMorphismClasses.horn20_base_edges.1)
  have h₂ : horn₂₀.ι₀₂ ≫ simplicialJoinInl _ _ ≫ c = LocalMorphismClasses.squareVertical 0 ≫ s :=
    (congrArg (fun f ↦ horn₂₀.ι₀₂ ≫ simplicialJoinInl _ _ ≫ f) hsc.symm).trans
      (congrArg (· ≫ s) LocalMorphismClasses.horn20_base_edges.2)
  have h₁' (v : (Δ[1] : SSet.{w}) _⦋0⦌) :
      P (mk ((LocalMorphismClasses.squareHorizontal 0 ≫ s).app (op ⦋0⦌) v)) := by
    rw [← h₁]
    exact h (horn₂₀.ι₀₁.app (op ⦋0⦌) v)
  have h₂' (v : (Δ[1] : SSet.{w}) _⦋0⦌) :
      P (mk ((LocalMorphismClasses.squareVertical 0 ≫ s).app (op ⦋0⦌) v)) := by
    rw [← h₂]
    exact h (horn₂₀.ι₀₂.app (op ⦋0⦌) v)
  have hi : simplicialJoinInr (Λ[2, 0] : SSet.{w}) Δ[0] ≫ horn20RightConeIsoSquare.hom =
      SSet.const (squareShapeVertex 1 1) := SaturatedPushoutSquares.inr_horn20RightConeIsoSquare
  have h₃ : simplicialJoinInr (Λ[2, 0] : SSet.{w}) Δ[0] ≫ c =
      SSet.const (s.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
    rw [← SSet.const_comp, ← hi, Category.assoc, hsc]
  rw [h₃, SSet.yonedaEquiv_const]
  refine hPush s ?_ (h₁' (stdSimplex.obj₀Equiv.symm 0)) (h₁' (stdSimplex.obj₀Equiv.symm 1))
    (h₂' (stdSimplex.obj₀Equiv.symm 1))
  rw [IsPushoutSquare, hsc]
  exact hc

/-- **Induction over small colimits.** Let `C` have small colimits and let `A` generate `C` under
small colimits. A property of objects of the homotopy category holds for all objects, if it holds
for the objects of `A` and passes to pushouts and to small coproducts. -/
theorem _root_.HigherToposTheory.GeneratesUnderSmallColimits.induction
    (hC : AdmitsSmallColimits.{u} C) {A : Set (C _⦋0⦌)} (hA : GeneratesUnderSmallColimits.{u} A)
    {P : ObjectProperty C.HomotopyCategory} (hP : ∀ V ∈ A, P (mk V))
    (hPush : ∀ s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C, IsPushoutSquare s →
      P (mk (s.app (op ⦋0⦌) (squareShapeVertex 0 0))) →
      P (mk (s.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
      P (mk (s.app (op ⦋0⦌) (squareShapeVertex 0 1))) →
      P (mk (s.app (op ⦋0⦌) (squareShapeVertex 1 1))))
    (hCoprod : ∀ (I : Type w) [Small.{u} I]
      (q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{w}) ⟶ C), IsCoproductDiagram q →
      (∀ i, P (mk ((simplicialJoinInl _ _ ≫ q).app (op ⦋0⦌) (discreteVertex i)))) →
      P (mk (colimitConeApex q))) (V : C _⦋0⦌) : P (mk V) := by
  have hstable {K : SSet.{w}} [FunctorToTypes.Small.{u} K] : StableUnderColimitsOfShape P K := by
    have : Small.{u} K.N :=
      small_of_injective (β := Σ n : ℕ, K _⦋n⦌) (f := fun x ↦ ⟨x.dim, x.simplex⟩) fun x y h ↦
        (SSet.N.ext_iff x y).2 (congrArg (fun z : Σ n : ℕ, K _⦋n⦌ ↦ SSet.S.mk z.2) h)
    obtain ⟨κ, hκ, h⟩ := HasCardinalLT.exists_regular_cardinal.{u} K.N
    refine LocalMorphismClasses.stableUnderColimitsOfShape_of_pushouts_coproducts (κ := κ)
      ⟨inferInstance, hκ, fun hK d ↦ ?_⟩ P (prop_of_isColimitDiagram_horn hPush) ?_ h
    · have := small_simplicialSet_of_hasCardinalLT hK
      obtain ⟨c, hd, hc⟩ := hC d
      refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hd⟩,
        (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
      rwa [Equiv.apply_symm_apply]
    · intro I hI
      have : Small.{u} I := hI.small
      rw [LocalMorphismClasses.stableUnderColimitsOfShape_iff_cones]
      exact fun c hc hP ↦ hCoprod I c hc fun i ↦ hP _
  have hP' : fullSubcategory C P = ⊤ := by
    refine hA P hP fun {K} _ p c hpc hc ↦ ?_
    let c₀ : simplicialJoin K (Δ[0] : SSet.{w}) ⟶ C := c
    have hpc' : simplicialJoinInl K (Δ[0] : SSet.{w}) ≫ c₀ = p ≫ (fullSubcategory C P).ι := hpc
    have hV := (LocalMorphismClasses.stableUnderColimitsOfShape_iff_cones P).1 hstable c₀ hc
      fun k ↦ by
        rw [hpc']
        exact (mem_fullSubcategory_obj_zero P _).1 (p.app (op ⦋0⦌) k).2
    have hr : Subcomplex.range c₀ ≤ fullSubcategory C P := by
      refine simplicialJoin_range_le_fullSubcategory P _ ?_ ?_
      · rw [hpc']
        rintro d _ ⟨a, rfl⟩
        exact (p.app d a).2
      · refine range_le_fullSubcategory_of_vertices P _ fun a ↦ ?_
        obtain rfl : a = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{w})) :=
          stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
        rw [← SSet.yonedaEquiv_comp, Category.id_comp]
        exact hV
    refine ⟨Subcomplex.lift c₀ hr, ?_, Subcomplex.lift_ι _ _⟩
    rw [← cancel_mono (fullSubcategory C P).ι]
    exact (Category.assoc _ _ _).trans ((congrArg _ (Subcomplex.lift_ι _ _)).trans hpc)
  exact (mem_fullSubcategory_obj_zero P V).1 (hP' ▸ Set.mem_univ V)

/-! ### Stability under diagonals -/

/-- A class `Q` of morphisms of the homotopy category of `C` is stable under diagonals if, for each
object `x` of a slice `C_{/y}` whose structure map is in `Q`, the image in `C` of each diagonal
`x ⟶ x × x` of the homotopy category of the slice is in `Q`. -/
@[expose] def IsStableUnderDiagonals (Q : MorphismProperty C.HomotopyCategory) : Prop :=
  ∀ {y : C _⦋0⦌} {x P : (sliceOver y) _⦋0⦌} {p q : mk P ⟶ mk x} {δ : mk x ⟶ mk P},
    Nonempty (IsLimit (BinaryFan.mk p q)) → δ ≫ p = 𝟙 _ → δ ≫ q = 𝟙 _ →
      Q (homMk (structEdge y x)) → Q ((mapHomotopyCategory (sliceProj y)).map δ)

/-- Each object of each slice of `C` has a product with itself in the homotopy category of the
slice. -/
@[expose] def HasSliceSquares (C : SSet.{w}) : Prop :=
  ∀ {y : C _⦋0⦌} (x : (sliceOver y) _⦋0⦌), ∃ (P : (sliceOver y) _⦋0⦌) (p q : mk P ⟶ mk x),
    Nonempty (IsLimit (BinaryFan.mk p q))

/-- The objects `V` such that each morphism from `V` lifts along each morphism of `Q`. -/
private def HasLifts (Q : MorphismProperty C.HomotopyCategory) :
    ObjectProperty C.HomotopyCategory :=
  fun V ↦ ∀ ⦃X Y : C _⦋0⦌⦄ (s : mk X ⟶ mk Y), Q s → ∀ g : V ⟶ mk Y, ∃ g' : V ⟶ mk X, g' ≫ s = g

private theorem hasLifts_of_isPushoutSquare {Q : MorphismProperty C.HomotopyCategory}
    (hQ : IsStableUnderDiagonals Q) (hP : HasSliceSquares C) {s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C}
    (hs : IsPushoutSquare s) (h₀₀ : HasLifts Q (mk (s.app (op ⦋0⦌) (squareShapeVertex 0 0))))
    (h₁₀ : HasLifts Q (mk (s.app (op ⦋0⦌) (squareShapeVertex 1 0))))
    (h₀₁ : HasLifts Q (mk (s.app (op ⦋0⦌) (squareShapeVertex 0 1)))) :
    HasLifts Q (mk (s.app (op ⦋0⦌) (squareShapeVertex 1 1))) := by
  intro X Y f hf g
  have : (sliceOver Y).Quasicategory := quasicategory_simplicialOvercategory _
  have hπ := isRightFibration_simplicialOvercategoryProjection
    (SSet.const Y : (Δ[0] : SSet.{w}) ⟶ C)
  obtain ⟨f, rfl⟩ : ∃ e : Edge X Y, homMk e = f := exists_edge_of_homotopyCategory_hom f
  obtain ⟨g, rfl⟩ : ∃ e : Edge _ Y, homMk e = g := exists_edge_of_homotopyCategory_hom g
  obtain ⟨x, rfl, rfl⟩ := exists_structEdge_eq f
  obtain ⟨v, hv, hg⟩ := exists_structEdge_eq g
  obtain ⟨t, ht, rfl, rfl⟩ := hs.exists_lift v hv.symm
  obtain ⟨ca, cb, av, bv, h⟩ := exists_isSquareWithSides t
  obtain ⟨P, p, q, ⟨hPl⟩⟩ := hP x
  have lift {a : (sliceOver Y) _⦋0⦌} (ha : HasLifts Q (mk ((sliceProj Y).app (op ⦋0⦌) a))) :
      Nonempty (mk a ⟶ mk x) := by
    obtain ⟨α, hα⟩ := ha _ hf (homMk (structEdge Y a))
    exact ⟨(exists_map_sliceProj_eq α hα).choose⟩
  obtain ⟨α⟩ := lift h₁₀
  obtain ⟨β⟩ := lift h₀₁
  obtain ⟨δ, hδp, hδq⟩ : ∃ δ : mk x ⟶ mk P, δ ≫ p = 𝟙 _ ∧ δ ≫ q = 𝟙 _ :=
    ⟨hPl.lift (BinaryFan.mk (𝟙 _) (𝟙 _)), hPl.fac _ ⟨.left⟩, hPl.fac _ ⟨.right⟩⟩
  obtain ⟨w, hwp, hwq⟩ : ∃ w : mk (t.app (op ⦋0⦌) (squareShapeVertex 0 0)) ⟶ mk P,
      w ≫ p = homMk ca ≫ α ∧ w ≫ q = homMk cb ≫ β :=
    ⟨hPl.lift (BinaryFan.mk _ _), hPl.fac _ ⟨.left⟩, hPl.fac _ ⟨.right⟩⟩
  obtain ⟨l, hl⟩ := h₀₀ _ (hQ ⟨hPl⟩ hδp hδq hf) ((mapHomotopyCategory (sliceProj Y)).map w)
  obtain ⟨l, -, hl⟩ := exists_hom_of_comp_eq hπ w δ l hl
  obtain ⟨γ, -, -⟩ := ht.exists_hom h α β (by
    rw [← hwp, ← hwq, ← hl, Category.assoc, Category.assoc, hδp, hδq])
  refine ⟨(mapHomotopyCategory (sliceProj Y)).map γ, (map_comp_structEdge γ).trans ?_⟩
  rw [hg]
  rfl

/-- Let `C` have small colimits, and let `Q` be a class of morphisms of the homotopy category of `C`
that is stable under diagonals. If the objects of a generating set have lifts along the morphisms
of `Q`, then every morphism of `Q` is an isomorphism. -/
theorem isIso_of_isStableUnderDiagonals (hC : AdmitsSmallColimits.{u} C)
    {Q : MorphismProperty C.HomotopyCategory} (hQ : IsStableUnderDiagonals Q)
    (hP : HasSliceSquares C) {A : Set (C _⦋0⦌)} (hA : GeneratesUnderSmallColimits.{u} A)
    (h : ∀ V ∈ A, ∀ ⦃X Y : C _⦋0⦌⦄ (s : mk X ⟶ mk Y), Q s →
      ∀ g : mk V ⟶ mk Y, ∃ g' : mk V ⟶ mk X, g' ≫ s = g)
    {X Y : C _⦋0⦌} {s : mk X ⟶ mk Y} (hs : Q s) : IsIso s := by
  have hall (V : C _⦋0⦌) : HasLifts Q (mk V) := by
    refine GeneratesUnderSmallColimits.induction hC hA h
      (fun s hs ↦ hasLifts_of_isPushoutSquare hQ hP hs) ?_ V
    intro I _ q hq hI X Y s hs g
    obtain ⟨hc⟩ := hq.nonempty_isColimit_cofan
    choose φ hφ using fun i ↦ hI i s hs (homMk (colimitConeLeg q (discreteVertex i)) ≫ g)
    refine ⟨Cofan.IsColimit.desc hc φ, Cofan.IsColimit.hom_ext hc _ _ fun i ↦ ?_⟩
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ s) (Cofan.IsColimit.fac hc φ i)).trans (hφ i))
  have : (sliceOver Y).Quasicategory := quasicategory_simplicialOvercategory _
  have hπ := isRightFibration_simplicialOvercategoryProjection
    (SSet.const Y : (Δ[0] : SSet.{w}) ⟶ C)
  obtain ⟨s, rfl⟩ : ∃ e : Edge X Y, homMk e = s := exists_edge_of_homotopyCategory_hom s
  obtain ⟨x, rfl, rfl⟩ := exists_structEdge_eq s
  obtain ⟨P, p, q, ⟨hPl⟩⟩ := hP x
  obtain ⟨t, ht⟩ := hall _ _ hs (𝟙 (mk Y))
  obtain ⟨δ, hδp, hδq⟩ : ∃ δ : mk x ⟶ mk P, δ ≫ p = 𝟙 _ ∧ δ ≫ q = 𝟙 _ :=
    ⟨hPl.lift (BinaryFan.mk (𝟙 _) (𝟙 _)), hPl.fac _ ⟨.left⟩, hPl.fac _ ⟨.right⟩⟩
  obtain ⟨e, he⟩ := exists_map_sliceProj_eq (v := x) (v' := x) (homMk (structEdge Y x) ≫ t)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ht).trans (Category.comp_id _)))
  obtain ⟨w, hwp, hwq⟩ : ∃ w : mk x ⟶ mk P, w ≫ p = 𝟙 _ ∧ w ≫ q = e :=
    ⟨hPl.lift (BinaryFan.mk _ _), hPl.fac _ ⟨.left⟩, hPl.fac _ ⟨.right⟩⟩
  obtain ⟨l, hl⟩ := hall _ _ (hQ ⟨hPl⟩ hδp hδq hs) ((mapHomotopyCategory (sliceProj Y)).map w)
  obtain ⟨l, -, hl⟩ := exists_hom_of_comp_eq hπ w δ l hl
  have hee : e = 𝟙 _ := by
    rw [← hwp, ← hwq, ← hl, Category.assoc, Category.assoc, hδp, hδq]
  refine ⟨t, he.symm.trans ?_, ht⟩
  rw [hee]
  exact (mapHomotopyCategory (sliceProj Y)).map_id _

end HigherAlgebra.BrownRepresentability
