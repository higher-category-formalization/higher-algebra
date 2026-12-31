module

public import HigherAlgebra.DGCategory.Nerve.DerivedTStructure
public import HigherAlgebra.Stable.LeftCompletionFunctor
import HigherAlgebra.DGCategory.Nerve.DerivedShift
import HigherAlgebra.Homology.ProjectiveTowers
import HigherAlgebra.Homology.TowerVanishing
import HigherAlgebra.Stable.SequentialDiagrams
import HigherAlgebra.Stable.TruncationFunctors
import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# The derived quasicategory is left complete

Let `A` be an abelian category with enough projective objects and let `M` be the nerve of the
bounded below complexes of projective objects of `A`. We prove that the t-structure on `M` is left
complete, by the criterion for left completeness of a stable quasicategory with a t-structure.

* Let `r` be a diagram indexed by the integers such that the homology of `r n` vanishes below degree
  `c - n`. We may replace `r n` by a complex that vanishes below degree `c - n`. Then the maps from
  a constant diagram to `r` are zero, because in each degree only finitely many steps of the diagram
  matter.
* A map to an object whose homology vanishes above degree `n` is a truncation if and only if it is
  an isomorphism on homology in the degrees up to `n`. So a tower of truncations is a tower of
  complexes with a limit in the bounded below complexes of projective objects, and the maps from the
  limit to the terms of the tower are truncations.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open HigherToposTheory
open HigherAlgebra.Homology HigherAlgebra.Nerve HigherAlgebra.Pointed
open HigherAlgebra.Stable
open HigherToposTheory.WeakExponentialLimit (constantDiagrams)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open HomologicalComplex (homologyMap)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet (Edge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A]
  {M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel}

section Homology

variable (M) in
/-- The homotopy category of the nerve is a full subcategory of the homotopy category of chain
complexes in `A`. -/
private theorem exists_functor_homotopyCategory :
    ∃ (F : M.toSSet.HomotopyCategory ⥤ HomotopyCategory A (.down ℤ))
      (e : ∀ x : M.toSSet _⦋0⦌, F.obj (SSet.HomotopyCategory.mk x) ≅
        (HomotopyCategory.quotient A _).obj (M.complex x)),
      F.Full ∧ F.Faithful ∧ ∀ (x y : M.toSSet _⦋0⦌) (E : M.toSSet.Edge x y),
        F.map (homMk E) ≫ (e y).hom =
          (e x).hom ≫ (HomotopyCategory.quotient A _).map (complexMap E) := by
  obtain ⟨F, hF, hF', -, hobj, -, hmap⟩ := M.exists_functor_homotopyCategory_of_chainComplexes
  let G := (isProjective A).ι.mapHomotopyCategory (.down ℤ)
  let e (x : M.toSSet _⦋0⦌) : (F ⋙ G).obj (SSet.HomotopyCategory.mk x) ≅
      (HomotopyCategory.quotient A _).obj (M.complex x) := eqToIso (congrArg G.obj (hobj x))
  refine ⟨F ⋙ G, e, inferInstance, inferInstance, fun x y E ↦ ?_⟩
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (hmap x y E)
  change G.map (F.map (homMk E)) ≫ eqToHom (congrArg G.obj (hobj y)) =
    eqToHom (congrArg G.obj (hobj x)) ≫
      G.map ((HomotopyCategory.quotient _ _).map (M.edgeEquivFullChainMap x y E).hom)
  rw [h, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, Category.assoc,
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- A chain homotopy gives an equation in the homotopy category of the nerve. -/
private theorem homMk_comp_eq_of_homotopy {x y z : M.toSSet _⦋0⦌} {E : M.toSSet.Edge x y}
    {E' : M.toSSet.Edge y z} {E'' : M.toSSet.Edge x z}
    (H : Homotopy (complexMap E ≫ complexMap E') (complexMap E'')) :
    homMk E ≫ homMk E' = homMk E'' := by
  obtain ⟨F, e, _, _, h⟩ := M.exists_functor_homotopyCategory
  refine F.map_injective ((cancel_mono (e z).hom).1 ?_)
  rw [Functor.map_comp, Category.assoc, h, reassoc_of% h x y E, h, ← Functor.map_comp,
    HomotopyCategory.eq_of_homotopy _ _ H]

/-- The maps in the homotopy category that are isomorphisms on homology in degree `n`. -/
private def IsHomologyIso (n : ℤ) {X Y : M.toSSet.HomotopyCategory} (f : X ⟶ Y) : Prop :=
  IsIso ((M.exists_homologyFunctor n).choose.map f)

private theorem isHomologyIso_homMk {n : ℤ} {x y : M.toSSet _⦋0⦌} {E : M.toSSet.Edge x y} :
    IsHomologyIso n (homMk E) ↔ IsIso (homologyMap (complexMap E) n) :=
  (MorphismProperty.isomorphisms A).arrow_mk_iso_iff
    (eqToIso ((M.exists_homologyFunctor n).choose_spec.2 x y E))

private theorem IsHomologyIso.comp {n : ℤ} {X Y Z : M.toSSet.HomotopyCategory} {f : X ⟶ Y}
    {g : Y ⟶ Z} (hf : IsHomologyIso n f) (hg : IsHomologyIso n g) : IsHomologyIso n (f ≫ g) := by
  rw [IsHomologyIso] at hf hg ⊢
  rw [Functor.map_comp]
  infer_instance

/-- Let the homology of `y` vanish in degree `n + 1`. The fiber of a map to `y` has no homology in
the degrees up to `n` if and only if the map is an isomorphism on homology in these degrees. -/
private theorem isZero_homology_fiber_iff (hC : IsStable M.toSSet) {d x y : M.toSSet _⦋0⦌}
    {k : M.toSSet.Edge d x} {f : M.toSSet.Edge x y}
    (h : HasFiberSequence (C := M.toSSet) k f) {n : ℤ}
    (hy : IsZero ((M.complex y).homology (n + 1))) :
    (∀ i ≤ n, IsZero ((M.complex d).homology i)) ↔
      ∀ i ≤ n, IsIso (homologyMap (complexMap f) i) := by
  have := M.quasicategory
  obtain ⟨c, l, ⟨σ, z, p, q, hσ, hs⟩, hc⟩ := h.exists_rotate hC
  have e (i : ℤ) := (nonempty_homology_iso_of_isSuspension hc i).some
  obtain ⟨p, δ, w, w', w'', h₁, h₂, h₃⟩ := exists_homology_exact
    ((hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ) (E := f)
    ((Equiv.symm_apply_eq _).1 hs.left).symm hs.corners.2.2.2
  refine ⟨fun hd i hi ↦ ?_, fun hf i hi ↦ ?_⟩
  · have h₄ (j : ℤ) (hj : j ≤ n + 1) : IsZero ((M.complex c).homology j) :=
      (hd (j - 1) (by lia)).of_iso (e j)
    have : Epi (homologyMap (complexMap f) i) :=
      (h₁ i).epi_f ((h₄ i (by lia)).eq_of_tgt _ _)
    have h₅ := (h₃ (i + 1)).mono_g ((h₄ (i + 1) (by lia)).eq_of_src _ _)
    dsimp only at h₅
    rw [add_sub_cancel_right] at h₅
    exact isIso_of_mono_of_epi _
  · have h₄ : IsZero ((M.complex c).homology (i + 1)) := by
      refine (h₂ (i + 1)).isZero_of_both_zeros ?_ ?_
      · have : Epi (homologyMap (complexMap f) (i + 1)) := by
          obtain hi | rfl := hi.lt_or_eq
          · have := hf (i + 1) (by lia)
            infer_instance
          · exact ⟨fun _ _ _ ↦ hy.eq_of_src _ _⟩
        exact (cancel_epi (homologyMap (complexMap f) (i + 1))).1 ((w _).trans comp_zero.symm)
      · have := hf (i + 1 - 1) (by lia)
        exact (cancel_mono (homologyMap (complexMap f) (i + 1 - 1))).1
          ((w'' _).trans zero_comp.symm)
    have h₅ := h₄.of_iso (e (i + 1)).symm
    rwa [add_sub_cancel_right] at h₅

end Homology

variable [EnoughProjectives A]

/-- Every map from a constant diagram to a diagram `r` with `r n` in degrees at least `c - n` is
zero. -/
private theorem subsingleton_constantDiagrams_hom_of_diagonalShift (hC : IsStable M.toSSet) (c : ℤ)
    (z : M.toSSet _⦋0⦌) (r : ((ihom intNerve).obj M.toSSet) _⦋0⦌)
    (hr : diagonalShift M.connective c (SSet.HomotopyCategory.mk r)) :
    Subsingleton (SSet.HomotopyCategory.mk ((constantDiagrams intNerve M.toSSet).app (op ⦋0⦌) z) ⟶
      SSet.HomotopyCategory.mk r) := by
  have := M.quasicategory
  obtain ⟨F, e, _, _, -⟩ := M.exists_functor_homotopyCategory
  let hF := Functor.FullyFaithful.ofFullyFaithful F
  let := Preadditive.ofFullyFaithful hF
  have : F.Additive := hF.additive_ofFullyFaithful
  choose p hp₀ i using fun n ↦ exists_iso_of_isZero_homology_of_lt
    (shift_connective_mk_iff.1 (diagonalShift_iff.1 hr n))
  have hp (n i : ℤ) (hi : i < c - n) : IsZero ((M.complex (p n)).X i) :=
    (isProjective A).ι.map_isZero (hp₀ n i hi)
  let j (n : ℤ) : F.obj (SSet.HomotopyCategory.mk (towerValue r n)) ≅
      (HomotopyCategory.quotient A _).obj (M.complex (p n)) := F.mapIso (i n).some.symm ≪≫ e (p n)
  let s (n : ℤ) := (j n).inv ≫ F.map (homMk (towerEdge r (Int.le_add_one (le_refl n)))) ≫
    (j (n + 1)).hom
  refine subsingleton_constantDiagrams_hom hC (fun w a ha n ↦ ?_) (fun w d ↦ ?_) z
  · have := eq_zero_of_comp_eq_of_isZero_X s hp (fun n ↦ (e w).inv ≫ F.map (a n) ≫ (j n).hom)
      (fun n ↦ by simp [s, ← ha n]) n
    rw [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at this
    exact F.map_injective (this.trans (F.map_zero _ _).symm)
  · obtain ⟨a, ha⟩ := exists_eq_comp_add_of_isZero_X s hp
      (fun n ↦ (e w).inv ≫ F.map (d n) ≫ (j (n + 1)).hom)
    refine ⟨fun n ↦ F.preimage ((e w).hom ≫ a n ≫ (j n).inv), fun n ↦ F.map_injective ?_⟩
    simp [s, ha]

/-- Let the homology of `y` vanish above degree `n`. A map to `y` is a truncation if and only if it
is an isomorphism on homology in the degrees up to `n`. -/
private theorem isLocalizationMorphism_shift_coconnective_iff {x y : M.toSSet _⦋0⦌}
    (f : M.toSSet.Edge x y) {n : ℤ} (hy : shift M.coconnective n (SSet.HomotopyCategory.mk y)) :
    IsLocalizationMorphism (shift M.coconnective n) (SSet.yonedaEquiv.symm f.edge) ↔
      ∀ i ≤ n, IsIso (homologyMap (complexMap f) i) := by
  have := M.quasicategory
  have hC := M.isStable_of_projective
  obtain ⟨d, k, hk⟩ := hC.exists_hasFiberSequence_left f
  have hp := (M.isTStructure_of_projective).isTruncationPair_add_one hC n
  rw [← isZero_homology_fiber_iff hC hk (shift_coconnective_mk_iff_forall.1 hy _ (by lia))]
  refine ⟨fun h i hi ↦ shift_connective_mk_iff.1 (hp.left_of_isLocalizationMorphism hC hk h) i
    (by lia), fun h ↦ hp.isLocalizationMorphism hC hk
      (shift_connective_mk_iff.2 fun i hi ↦ h i (by lia)) hy⟩

/-- Every tower of truncations is the tower of the truncations of an object. -/
private theorem exists_edge_constantDiagrams_of_mem_leftCompletion
    (y : ((ihom intNerve).obj M.toSSet) _⦋0⦌)
    (hy : y ∈ (leftCompletion M.coconnective).obj (op ⦋0⦌)) :
    ∃ (x : M.toSSet _⦋0⦌) (e : Edge ((constantDiagrams intNerve M.toSSet).app (op ⦋0⦌) x) y),
      ∀ n : ℤ, IsLocalizationMorphism (shift M.coconnective (-n))
        (SSet.yonedaEquiv.symm (e.map (evalAtVertex (intVertex n) M.toSSet)).edge) := by
  have := M.quasicategory
  have hC := M.isStable_of_projective
  obtain ⟨h₀, h₁⟩ := (mem_fullSubcategory_obj_zero _ _).1 hy
  replace h₀ (n : ℤ) : shift M.coconnective (-n) (SSet.HomotopyCategory.mk (towerValue y n)) :=
    h₀ n
  have h₂ (m n : ℤ) (h : m ≤ n) := (isLocalizationMorphism_shift_coconnective_iff (towerEdge y h)
    (h₀ n)).1 (by rw [yonedaEquiv_symm_towerEdge]; exact h₁ m n h)
  -- The object is the limit of the tower, constructed with complexes.
  obtain ⟨X, g, hX, hX', hg, hg'⟩ := exists_isIso_homologyMap_of_tower
    (fun k : ℕ ↦ M.complex (towerValue y (-k)))
    (fun k n ↦ ((M.vertex (towerValue y (-k))).obj.X n).property)
    (fun k ↦ by
      obtain ⟨a, ha⟩ := (boundedBelow_iff _).1 (M.vertex (towerValue y (-k))).property
      exact (boundedBelow_iff _).2 ⟨a, fun n hn ↦ (isProjective A).ι.map_isZero (ha n hn)⟩)
    (fun k ↦ complexMap (towerEdge y (show -((k + 1 : ℕ) : ℤ) ≤ -k by lia)))
    (fun k i hi ↦ h₂ _ _ _ i (by lia))
    (fun k ↦ shift_coconnective_mk_iff_forall.1 (h₀ (-k)) _ (by lia))
  obtain ⟨a, ha⟩ := (boundedBelow_iff X).1 hX'
  obtain ⟨x, f, hx, hf⟩ := M.exists_vertex_isIso_homologyMap X a
  choose E hE using fun k : ℕ ↦ M.exists_edge_complexMap_eq (f ≫ g k)
  have hE' (k : ℕ) (i : ℤ) (hi : i ≤ k) : IsHomologyIso i (homMk (E k)) := by
    rw [isHomologyIso_homMk, hE, HomologicalComplex.homologyMap_comp]
    have := hg' k i hi
    have : IsIso (homologyMap f i) := by
      obtain hi | hi := lt_or_ge i a
      · exact (isZero_homology_of_isZero (hx i hi)).isIso
          (ShortComplex.isZero_homology_of_isZero_X₂ _ (ha i hi)) _
      · exact hf i hi
    infer_instance
  have hE₁ (k l : ℕ) (hl : k ≤ l) :
      homMk (E l) ≫ homMk (towerEdge y (show -(l : ℤ) ≤ -k by lia)) = homMk (E k) := by
    induction l, hl using Nat.le_induction with
    | base => rw [homMk_towerEdge_refl, Category.comp_id]
    | succ l hl ih =>
      rw [← ih, ← homMk_towerEdge_comp y (show -((l + 1 : ℕ) : ℤ) ≤ -l by lia) (by lia),
        ← Category.assoc]
      congr 1
      obtain ⟨H⟩ := hg l
      refine homMk_comp_eq_of_homotopy ?_
      rw [hE, hE, Category.assoc]
      exact H.compLeft f
  -- The maps to the terms of the tower with nonnegative index are composites.
  let q (n : ℤ) := homMk (E (-n).toNat) ≫ homMk (towerEdge y (show -((-n).toNat : ℤ) ≤ n by lia))
  have hq (n : ℤ) : ∃ p : M.toSSet.Edge x (towerValue y n), homMk p = q n :=
    exists_edge_of_homotopyCategory_hom (q n)
  choose p hp using hq
  have hp' (n i : ℤ) (hi : i ≤ -n) : IsHomologyIso i (homMk (p n)) := by
    rw [hp]
    exact (hE' _ i (by lia)).comp (isHomologyIso_homMk.2 (h₂ _ n _ i hi))
  obtain ⟨e, he⟩ := exists_edge_constantDiagrams p fun n ↦ by
    rw [hp, hp]
    dsimp only [q]
    rw [Category.assoc, homMk_towerEdge_comp, ← hE₁ (-(n + 1)).toNat (-n).toNat (by lia),
      Category.assoc, homMk_towerEdge_comp]
  refine ⟨x, e, fun n ↦ (congrArg (fun s ↦ IsLocalizationMorphism (shift M.coconnective (-n))
    (SSet.yonedaEquiv.symm s)) (he n)).mpr ?_⟩
  exact (isLocalizationMorphism_shift_coconnective_iff (p n) (h₀ n)).2 fun i hi ↦
    isHomologyIso_homMk.1 (hp' n i hi)

variable (M) in
/-- **The derived quasicategory is left complete.** Let `A` be an abelian category with enough
projective objects. The t-structure on the nerve of the bounded below complexes of projective
objects of `A` is left complete: every object is the limit of its truncations, and every tower of
truncations comes from an object. -/
theorem isLeftComplete_coconnective : IsLeftComplete M.coconnective := by
  have := M.quasicategory
  have hC := M.isStable_of_projective
  have hT := M.isTStructure_of_projective
  obtain ⟨θ, hθ⟩ := hT.exists_isLeftCompletionFunctor hC
  exact ⟨θ, hθ, hθ.categoricalEquivalences hC hT
    (subsingleton_constantDiagrams_hom_of_diagonalShift hC)
      exists_edge_constantDiagrams_of_mem_leftCompletion⟩

end HigherAlgebra.DGCategory.NerveModel
