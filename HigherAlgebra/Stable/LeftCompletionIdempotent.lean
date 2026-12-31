module

public import HigherAlgebra.Stable.LeftCompletionFunctor
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Stable.LeftCompletion
import HigherAlgebra.Stable.LeftCompletionBounded
import HigherAlgebra.Stable.LeftCompletionMap
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.LocalizationIntersection
import HigherToposTheory.Chapter6.RelativeHomotopyReflection
import HigherToposTheory.Chapter6.RepresentedConeLocality
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# The left completion is left complete

Let `C` be a stable quasicategory with a t-structure, let `T` be its left completion, and let `θ` be
a canonical functor from `C` to `T`. We prove that `T` is left complete.

The functor `θ` is t-exact, so it induces a functor from `T` to the left completion of `T`, which
sends a tower `x` to the tower `n ↦ θ (x n)`. This functor is an equivalence, because the left
completions of `C` and `T` only depend on the left bounded objects, and `θ` is an equivalence on
these. It remains to show that it is equivalent to a canonical functor `Θ` of `T`.

Since `Θ x n` is left bounded, it has the form `θ (s n x)` for a functor `s` with values in the left
bounded objects of `C`. Then `s n x` is equivalent to `θ (s n x) n`, and hence to `Θ x n n`. The map
`x ⟶ Θ x n` is a localization with respect to the towers with values in `C≤-n`. For the tower
`m ↦ x (max m n)` there is a second localization of this kind, whose value at `n` is an equivalence.
So `x n` is equivalent to `Θ x n n` and to `s n x`, and `θ (x n)` is equivalent to `Θ x n`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.SliceClassification (areHomotopic_of_comp_fullSubcategory_ι homEdge
  homEdge_yoneda)
open HigherAlgebra.Nerve HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

section Truncation

/-- Let `x` be a tower and let `p ≤ q` and `k ≤ q`. If `q = k` or `q = p`, then the map `x p ⟶ x q`
is a localization with respect to `C≤-k`. In the second case it is an equivalence. -/
private theorem isLocalizationMorphism_towerEdge (hC : IsStable C) (h : IsTStructure P Q)
    {x : ((ihom intNerve.{u}).obj C) _⦋0⦌} (hx : x ∈ (leftCompletion Q).obj (op ⦋0⦌)) {p q k : ℤ}
    (hpq : p ≤ q) (hk : k ≤ q) (h' : q = k ∨ q ≤ p) :
    IsLocalizationMorphism (shift Q (-k)) (SSet.yonedaEquiv.symm (towerEdge x hpq).edge) := by
  obtain ⟨hQ, hF⟩ := (mem_fullSubcategory_obj_zero _ _).1 hx
  replace hQ (n : ℤ) : shift Q (-n) (mk (towerValue x n)) := hQ n
  have hq : IsLocalizationMorphism (shift Q (-q))
      (SSet.yonedaEquiv.symm (towerEdge x hpq).edge) := by
    rw [yonedaEquiv_symm_towerEdge]
    exact hF p q hpq
  obtain rfl | hqp := h'
  · exact hq
  · refine IsLocalizationMorphism.of_mem_arrowsInvertedBy
      (h.shift_right_mono hC (neg_le_neg hk) _ (hQ q)) fun z _ ↦ ?_
    exact LocalEquivalences.representedEdge_of_equivalence z ((isEquivalenceEdge_edge_iff _).2
      (hq.isIso_homMk_of_mem (h.shift_right_mono hC (neg_le_neg hqp) _ (hQ p))))

/-- If `x` is a tower, then the diagram `m ↦ x (max m n)` is a tower. -/
private theorem reindexDiagram_max_mem (hC : IsStable C) (h : IsTStructure P Q)
    {x : ((ihom intNerve.{u}).obj C) _⦋0⦌} (hx : x ∈ (leftCompletion Q).obj (op ⦋0⦌)) (n : ℤ)
    (hm : Monotone fun m ↦ max m n) :
    (reindexDiagram C (fun m ↦ max m n) hm).app (op ⦋0⦌) x ∈ (leftCompletion Q).obj (op ⦋0⦌) := by
  refine (mem_fullSubcategory_obj_zero _ _).2 ⟨fun m ↦ ?_, fun m k hmk ↦ ?_⟩
  · have hQ := ((mem_fullSubcategory_obj_zero _ _).1 hx).1 (max m n)
    refine (congrArg (fun y ↦ shift Q (-m) (mk y)) (towerValue_reindexDiagram _ hm x m)).mpr ?_
    exact h.shift_right_mono hC (neg_le_neg (le_max_left m n)) _ hQ
  · have := isLocalizationMorphism_towerEdge hC h hx (hm hmk) (le_max_left k n) (by
      obtain hk | hk := le_total n k
      · exact .inl (max_eq_left hk)
      · exact .inr ((max_eq_right hk).trans_le (le_max_right m n)))
    rw [yonedaEquiv_symm_towerEdge] at this
    refine (congrArg (IsLocalizationMorphism _) ?_).mpr this
    refine (congrArg (intArrow m k hmk ≫ ·)
      (functionSpaceVertexEquiv_symm_reindexDiagram _ hm x)).trans ?_
    rw [← Category.assoc, intArrow_comp_intMap]

/-- A localization `x ⟶ y` with respect to the towers with values in `C≤-n` is an equivalence at the
integer `n`. -/
private theorem isIso_homMk_map_evalAtVertex (hC : IsStable C) (h : IsTStructure P Q) (n : ℤ)
    {x y : (leftCompletion Q : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (he : IsLocalizationMorphism (leftCompletionClass Q (shift Q (-n)))
      (SSet.yonedaEquiv.symm e.edge)) :
    IsIso (homMk (e.map ((leftCompletion Q).ι ≫ evalAtVertex (intVertex n) C))) := by
  have : (leftCompletion Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let ι := (leftCompletion Q).ι
  have hι : (SSet.mapHomotopyCategory ι).FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι _).ordinary.some
  have hm : Monotone fun m : ℤ ↦ max m n := fun _ _ h ↦ max_le_max_right n h
  let z : (leftCompletion Q : SSet.{u}) _⦋0⦌ := ⟨_, reindexDiagram_max_mem hC h x.2 n hm⟩
  -- The maps `x m ⟶ x (max m n)` form a map `a` from `x` to the tower `z`.
  obtain ⟨a, ha⟩ : ∃ a : Edge x z, ∀ m : ℤ,
      SSet.yonedaEquiv.symm (a.map (ι ≫ evalAtVertex (intVertex m) C)).edge =
        SSet.yonedaEquiv.symm (towerEdge x.1 (le_max_left m n)).edge := by
    obtain ⟨η, hη⟩ := exists_homotopy_reindexDiagram C id (fun m ↦ max m n) monotone_id hm
      fun m ↦ le_max_left m n
    let f : (Δ[1] : SSet.{u}) ⟶ (ihom intNerve.{u}).obj C := lift (SSet.const x.1) (𝟙 _) ≫ η.h
    have hf (i : Fin 2) : f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) =
        η.h.app (op ⦋0⦌) (x.1, SSet.stdSimplex.obj₀Equiv.symm i) := by
      have := const_app_zero_vertex (A := Δ[1]) x.1 (SSet.stdSimplex.obj₀Equiv.symm i)
      exact congrArg (η.h.app (op ⦋0⦌)) (Prod.ext this rfl)
    have h₀ : f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = x.1 := by
      refine (hf 0).trans ((ConcreteCategory.congr_hom (congr_app η.h₀ (op ⦋0⦌)) x.1).trans ?_)
      rw [reindexDiagram_id]
      rfl
    have h₁ : f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = z.1 :=
      (hf 1).trans (ConcreteCategory.congr_hom (congr_app η.h₁ (op ⦋0⦌)) x.1)
    obtain ⟨g, hg⟩ : ∃ g : (Δ[1] : SSet.{u}) ⟶ leftCompletion Q, g ≫ ι = f := by
      refine ⟨SSet.Subcomplex.lift f (range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_),
        SSet.Subcomplex.lift_ι _ _⟩
      have : f.app (op ⦋0⦌) v ∈ (leftCompletion Q).obj (op ⦋0⦌) := by
        obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
        fin_cases i
        · exact h₀ ▸ x.2
        · exact h₁ ▸ z.2
      exact (mem_fullSubcategory_obj_zero _ _).1 this
    have hg' (v) : (g.app (op ⦋0⦌) v).1 = f.app (op ⦋0⦌) v := by
      have := ConcreteCategory.congr_hom (congr_app hg (op ⦋0⦌)) v
      exact this
    obtain ⟨a, ha⟩ := exists_edge_yonedaEquiv_symm g (a := x) (b := z)
      (Subtype.ext ((hg' _).trans h₀)) (Subtype.ext ((hg' _).trans h₁))
    refine ⟨a, fun m ↦ ?_⟩
    rw [yonedaEquiv_symm_edge_map, ha, ← Category.assoc, hg]
    exact hη x.1 m
  have hz : leftCompletionClass Q (shift Q (-n)) (mk z) := leftCompletionClass_iff.2 fun m ↦ by
    refine (congrArg (fun y ↦ shift Q (-n) (mk y)) (towerValue_reindexDiagram _ hm x.1 m)).mpr ?_
    exact h.shift_right_mono hC (neg_le_neg (le_max_right m n)) _
      (((mem_fullSubcategory_obj_zero _ _).1 x.2).1 (max m n))
  -- The map `a` is a localization of diagrams, and hence also a localization of towers.
  have hl : IsLocalizationMorphism (leftCompletionClass Q (shift Q (-n)))
      (SSet.yonedaEquiv.symm a.edge) := by
    refine RelativeHomotopyBoundary.isLocalizationMorphism_of_bijective_precompose _ e he a hz
      fun w hw ↦ ?_
    have hp := isLocalizationMorphism_pointwiseProperty hC (K := intNerve.{u})
      (A := fun _ ↦ shift P (-n + 1)) (B := fun _ ↦ shift Q (-n))
      (fun _ ↦ h.isTruncationPair_add_one hC (-n)) (fun _ ↦ le_rfl) (a.map ι) fun k ↦ by
        obtain ⟨m, rfl⟩ : ∃ m, intVertex m = k := ⟨level k, intVertex_level k⟩
        refine (congrArg (IsLocalizationMorphism _) (ha m)).mpr
          (isLocalizationMorphism_towerEdge hC h x.2 _ (le_max_right m n) ?_)
        obtain hk | hk := le_total n m
        · exact .inr (max_eq_left hk).le
        · exact .inl (max_eq_right hk)
    have hw' : pointwiseProperty (fun _ : intNerve.{u} _⦋0⦌ ↦ shift Q (-n)) (mk w.1) := fun k ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, intVertex m = k := ⟨level k, intVertex_level k⟩
      exact (congrArg (fun y ↦ shift Q (-n) (mk y)) (evalAtVertex_app_eq_towerValue w.1 m)).mpr
        (leftCompletionClass_iff.1 hw m)
    have hb := hp.bijective_homMk_comp hw'
    refine (Function.Bijective.of_comp_iff' (hι.homEquiv (X := mk x) (Y := mk w)).bijective _).1 ?_
    refine (congrArg Function.Bijective (funext fun t ↦ ?_)).mp
      (hb.comp (hι.homEquiv (X := mk z) (Y := mk w)).bijective)
    exact ((SSet.mapHomotopyCategory ι).map_comp (homMk a) t).symm
  obtain ⟨m, hm', hem⟩ := he.exists_isIso_comp hl
  have hi : IsIso (homMk (a.map (ι ≫ evalAtVertex (intVertex n) C))) := by
    refine (isEquivalenceEdge_edge_iff _).1 ((congrArg IsEquivalenceEdge (ha n)).mpr
      ((isEquivalenceEdge_edge_iff _).2 (IsLocalizationMorphism.isIso_homMk_of_mem
        (isLocalizationMorphism_towerEdge hC h x.2 _ (le_max_right n n) (.inl (max_self n))) ?_)))
    exact ((mem_fullSubcategory_obj_zero _ _).1 x.2).1 n
  let G := SSet.mapHomotopyCategory (ι ≫ evalAtVertex (intVertex n) C)
  have hG : G.map (homMk e) ≫ G.map (homMk m) = G.map (homMk a) := by rw [← G.map_comp, hem]
  have : IsIso (G.map (homMk e) ≫ G.map (homMk m)) := hG ▸ hi
  exact IsIso.of_isIso_comp_right (G.map (homMk e)) (G.map (homMk m))

end Truncation

variable {θ : C ⟶ leftCompletion Q}

/-- A canonical functor from `C` to its left completion induces an equivalence between the left
completions, because it is an equivalence on the left bounded objects. -/
private theorem categoricalEquivalences_of_comp_ι_eq (hC : IsStable C) (h : IsTStructure P Q)
    (hθ : IsLeftCompletionFunctor Q θ) {F : (leftCompletion Q : SSet.{u}) ⟶ leftCompletion
      (leftCompletionClass Q Q : ObjectProperty (leftCompletion Q : SSet.{u}).HomotopyCategory)}
    (hF : F ≫ (leftCompletion _).ι = (leftCompletion Q).ι ≫ (ihom intNerve).map θ) :
    SSet.categoricalEquivalences F := by
  have : (leftCompletion Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hT := h.isStable_leftCompletion hC
  have hT' := h.isTStructure_leftCompletion hC
  have hB := h.isClosedUnderFiberSequences_bounded_right hC
  have hB' := hT'.isClosedUnderFiberSequences_bounded_right hT
  have hS := hB.isStable_fullSubcategory hC
  have hS' := hB'.isStable_fullSubcategory hT
  have ht := h.isTStructure_bounded_right hC
  have ht' := hT'.isTStructure_bounded_right hT
  obtain ⟨θ₁, hθ₁, he⟩ := hθ.exists_categoricalEquivalences_bounded hC h
  have hθ₁' : IsTExact _ _ (restrictClass _ _) (restrictClass _ _) θ₁ :=
    .of_comp_ι (hθ₁ ▸ (IsTExact.ι (P := P) (Q := Q) hC hB).comp (hθ.isTExact hC h))
  obtain ⟨i, hi⟩ := (IsTExact.ι (P := P) (Q := Q) hC hB).exists_leftCompletion hS hC ht h
  obtain ⟨i', hi'⟩ := (IsTExact.ι (P := leftCompletionClass Q P) (Q := leftCompletionClass Q Q)
    hT hB').exists_leftCompletion hS' hT ht' hT'
  obtain ⟨j, hj⟩ := hθ₁'.exists_leftCompletion hS hS' ht ht'
  have := h.isIso_leftCompletion_bounded hC hi
  have := hT'.isIso_leftCompletion_bounded hT hi'
  have hij : i ≫ F = j ≫ i' := by
    rw [← cancel_mono (leftCompletion _).ι, Category.assoc, Category.assoc, hF, hi',
      ← Category.assoc, hi, ← Category.assoc, hj, Category.assoc, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, hθ₁]
  rw [show F = inv i ≫ j ≫ i' by rw [← hij, IsIso.inv_hom_id_assoc]]
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _
      (hθ₁'.categoricalEquivalences_leftCompletion he hS hS' ht ht' hj)
      (SSet.categoricalEquivalences.of_isIso _))

omit [C.Quasicategory] in
/-- The transformation of a canonical functor, with its components as edges. -/
private theorem exists_homotopy_homEdge (hθ : IsLeftCompletionFunctor Q θ) :
    ∃ η : SSet.Homotopy (snd intNerve C) (uncurry (θ ≫ (leftCompletion Q).ι)),
      ∀ p : (intNerve.{u} ⊗ C : SSet.{u}) _⦋0⦌, IsLocalizationMorphism (shift Q (-level p.1))
        (SSet.yonedaEquiv.symm (homEdge η p).edge) := by
  obtain ⟨η, hη⟩ := hθ
  refine ⟨η, fun p ↦ ?_⟩
  have := hη (level p.1) p.2
  rw [intVertex_level] at this
  exact (congrArg (IsLocalizationMorphism _) (homEdge_yoneda η p)).mpr this

/-- Let `s` be a functor from `ℤ × K` to `C` such that `s n x` lies in `C≤-n`. Then `s n x` is
naturally equivalent to the value at `n` of the tower `θ (s n x)`. -/
private theorem areHomotopic_lift_comp (hθ : IsLeftCompletionFunctor Q θ) {K : SSet.{u}}
    {s : intNerve.{u} ⊗ K ⟶ C}
    (hs : ∀ p : (intNerve.{u} ⊗ K : SSet.{u}) _⦋0⦌, shift Q (-level p.1) (mk (s.app (op ⦋0⦌) p))) :
    AreHomotopic s (lift (fst _ _) (s ≫ θ) ≫ uncurry (leftCompletion Q).ι) := by
  obtain ⟨κ, hκ⟩ := exists_homotopy_homEdge hθ
  refine areHomotopic_of_pointwise_isIso ((lift (fst _ _) s ▷ Δ[1]) ≫ κ.h) ?_ ?_ fun p ↦ ?_
  · exact (congrArg (lift (fst _ _) s ≫ ·) κ.h₀).trans (CartesianMonoidalCategory.lift_snd _ _)
  · refine (congrArg (lift (fst _ _) s ≫ ·) κ.h₁).trans ?_
    rw [uncurry_natural_left, ← Category.assoc]
    rfl
  · have hi := (isEquivalenceEdge_edge_iff _).2
      ((hκ ((lift (fst _ _) s).app (op ⦋0⦌) p)).isIso_homMk_of_mem (hs p))
    refine (congrArg IsEquivalenceEdge ((homEdge_yoneda κ _).trans ?_)).mp hi
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]

/-- Let `Θ` be a canonical functor of the left completion. Then the value `x n` of a tower `x` is
naturally equivalent to the value at `n` of the tower `Θ x n`. -/
private theorem areHomotopic_uncurry_ι (hC : IsStable C) (h : IsTStructure P Q)
    {Θ : (leftCompletion Q : SSet.{u}) ⟶ leftCompletion
      (leftCompletionClass Q Q : ObjectProperty (leftCompletion Q : SSet.{u}).HomotopyCategory)}
    (hΘ : IsLeftCompletionFunctor (leftCompletionClass Q Q) Θ) :
    AreHomotopic (uncurry (leftCompletion Q).ι) (lift (fst _ _) (uncurry (Θ ≫ (leftCompletion
      (leftCompletionClass Q Q)).ι)) ≫ uncurry (leftCompletion Q).ι) := by
  obtain ⟨η, hη⟩ := exists_homotopy_homEdge hΘ
  refine areHomotopic_of_pointwise_isIso
    (lift (fst _ _ ≫ fst _ _) η.h ≫ uncurry (leftCompletion Q).ι) ?_ ?_ fun p ↦ ?_
  · have : SSet.ι₀ ≫ lift (fst _ _ ≫ fst _ _) η.h = lift (fst _ _) (SSet.ι₀ ≫ η.h) := rfl
    rw [← Category.assoc, this, η.h₀, CartesianMonoidalCategory.lift_fst_snd, Category.id_comp]
  · have : SSet.ι₁ ≫ lift (fst _ _ ≫ fst _ _) η.h = lift (fst _ _) (SSet.ι₁ ≫ η.h) := rfl
    rw [← Category.assoc, this, η.h₁]
  · have := hη p
    rw [h.shift_leftCompletionClass hC h.2.1] at this
    have hi := (isEquivalenceEdge_edge_iff _).2
      (isIso_homMk_map_evalAtVertex hC h (level p.1) (homEdge η p) this)
    refine (congrArg IsEquivalenceEdge ?_).mp hi
    rw [yonedaEquiv_symm_edge_map, homEdge_yoneda, intVertex_level, ← Category.assoc,
      comp_evalAtVertex, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
    rfl

/-- **The left completion is left complete.** The left completion of a stable quasicategory with a
t-structure is left complete with respect to its own t-structure. -/
theorem IsTStructure.isLeftComplete_leftCompletion (hC : IsStable C) (h : IsTStructure P Q) :
    IsLeftComplete (leftCompletionClass Q Q :
      ObjectProperty (leftCompletion Q : SSet.{u}).HomotopyCategory) := by
  have : (leftCompletion Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hT := h.isStable_leftCompletion hC
  have hT' := h.isTStructure_leftCompletion hC
  obtain ⟨θ, hθ⟩ := h.exists_isLeftCompletionFunctor hC
  obtain ⟨Θ, hΘ⟩ := hT'.exists_isLeftCompletionFunctor hT
  obtain ⟨F, hF⟩ := (hθ.isTExact hC h).exists_leftCompletion hC hT h hT'
  have hFe := categoricalEquivalences_of_comp_ι_eq hC h hθ hF
  let R := uncurry (Θ ≫ (leftCompletion (leftCompletionClass Q Q)).ι)
  have hR (p : (intNerve.{u} ⊗ (leftCompletion Q : SSet.{u}) : SSet.{u}) _⦋0⦌) :
      shift (leftCompletionClass Q Q) (-level p.1) (mk (R.app (op ⦋0⦌) p)) := by
    obtain ⟨η, hη⟩ := exists_homotopy_homEdge hΘ
    exact (hη p).prop_target
  -- The objects `Θ x n` are left bounded, so they have the form `θ (s n x)`.
  obtain ⟨s, hs, hsR⟩ : ∃ s : intNerve.{u} ⊗ (leftCompletion Q : SSet.{u}) ⟶ C,
      (∀ p, shift Q (-level p.1) (mk (s.app (op ⦋0⦌) p))) ∧ AreHomotopic (s ≫ θ) R := by
    obtain ⟨θ₁, hθ₁, he⟩ := hθ.exists_categoricalEquivalences_bounded hC h
    obtain ⟨ρ, -, hρ⟩ := (SSet.categoricalEquivalences_iff_exists_inverse θ₁).1 he
    rw [← areHomotopic_iff_functionSpaceIsoClass_eq] at hρ
    let R₁ : intNerve.{u} ⊗ (leftCompletion Q : SSet.{u}) ⟶ fullSubcategory
        (leftCompletion Q : SSet.{u}) (bounded (leftCompletionClass Q Q)) :=
      SSet.Subcomplex.lift R (range_le_fullSubcategory_of_vertices _ _ fun p ↦ ⟨_, hR p⟩)
    have hR₁ : R₁ ≫ (fullSubcategory _ _).ι = R := SSet.Subcomplex.lift_ι _ _
    let s := R₁ ≫ ρ ≫ (fullSubcategory C (bounded Q)).ι
    have hsR : AreHomotopic (s ≫ θ) R := by
      have := (hρ.comp_left R₁).comp_right (HigherToposTheory.fullSubcategory _ _).ι
      rw [Category.comp_id, hR₁, Category.assoc, Category.assoc, hθ₁] at this
      exact this
    refine ⟨s, fun p ↦ ?_, hsR⟩
    refine hθ.prop_of_leftCompletionClass (isClosedUnderIsomorphisms_shift hC h.2.1 _)
      ((mem_fullSubcategory_obj_zero _ _).1 ((R₁ ≫ ρ).app (op ⦋0⦌) p).2) ?_
    rw [← h.shift_leftCompletionClass hC h.2.1]
    exact (isClosedUnderIsomorphisms_shift hT hT'.2.1 _).of_iso (hsR.iso_app_zero p).some.symm
      (hR p)
  have : (leftCompletion (leftCompletionClass Q Q : ObjectProperty
    (leftCompletion Q : SSet.{u}).HomotopyCategory) : SSet.{u}).Quasicategory :=
      fullSubcategory_quasicategory _
  have hsι : AreHomotopic (uncurry (leftCompletion Q).ι) s :=
    (areHomotopic_uncurry_ι hC h hΘ).trans
      (((AreHomotopic.lift (.refl _) hsR.symm).comp_right _).trans
        (areHomotopic_lift_comp hθ hs).symm)
  have hR' : AreHomotopic (uncurry (leftCompletion Q).ι ≫ θ) R := (hsι.comp_right θ).trans hsR
  have key : AreHomotopic (F ≫ (leftCompletion (leftCompletionClass Q Q)).ι)
      (Θ ≫ (leftCompletion (leftCompletionClass Q Q)).ι) := by
    rw [hF, ← curry_uncurry (_ ≫ (ihom intNerve).map θ), ← curry_uncurry (Θ ≫ _),
      areHomotopic_curry_iff, uncurry_natural_right]
    exact hR'
  exact ⟨Θ, hΘ, categoricalEquivalences_of_areHomotopic
    (areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ key) hFe⟩

end HigherAlgebra.Stable
