module

public import HigherAlgebra.Nerve.ArrowValues
public import HigherAlgebra.Nerve.FacePositions
public import HigherAlgebra.Pointed.SuspensionGridMaps
import HigherAlgebra.Limits.KanExtensionTransformations

/-!
# Suspension cubes

A diagram on the faces of the `n`-simplex is a suspension cube if it is zero at the proper nonempty
faces and its value at the empty face is the colimit of the values at the nonempty faces. Then the
value at the empty face is the `n`-fold suspension of the value at the whole simplex. We choose the
isomorphism as follows (`IsCubeComparison`). We compare the cube with a suspension grid along the
positions of the faces. The value of the grid at `(n, n)` is an iterated suspension, for a given
functorial choice of suspension squares.

* `IsSuspensionCube.exists_isCubeComparison` and `IsSuspensionCube.eq_of_isCubeComparison` : a
  morphism `c : E (whole) ⟶ A` in the homotopy category gives exactly one morphism from `E (empty)`
  to the `n`-fold suspension of `A`.
* `IsSuspensionCube.isIso_of_isCubeComparison` : it is an isomorphism if `c` is.
* `IsSuspensionCube.comp_eq_comp` : it is natural for transformations of cubes.
-/

public section

open CategoryTheory Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.SimplexCategory
open HigherAlgebra.SimplexCategory.Faces (IsNonempty isNonempty_iff vertices_injective
  vertices_whole vertices_subset position position_whole position_empty inf_ne_sup_compl
  isPointwiseLeftKan_position)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.SliceClassification (homotopyPrecomp)
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk)
open scoped Simplicial MonoidalCategory

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} {n : ℕ}

/-- A diagram on the faces of the `n`-simplex is a suspension cube if it is zero at the proper
nonempty faces and is a left Kan extension of its restriction to the nonempty faces. -/
structure IsSuspensionCube [C.Quasicategory] (E : smallNerve.{u} (Faces n) ⟶ C) : Prop where
  intro ::
  isPointwiseLeftKan : IsPointwiseLeftKan (smallProperty (IsNonempty n)) E
  isZero (f : Faces n) : IsNonempty n f → f ≠ Faces.whole n →
    IsZero C (E.app _ (nerveEquiv.symm (AsSmall.up.obj f)))

/-- Let `c` be a morphism from the value of `E` at the whole simplex to an object `A`. The morphism
`κ` from the value at the empty face to the `n`-fold suspension of `A` is the comparison for `c`, if
it comes from a transformation from `E` to a suspension grid. -/
@[expose] def IsCubeComparison (s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (E : smallNerve.{u} (Faces n) ⟶ C) {x y : C _⦋0⦌} {A : C.HomotopyCategory} (c : mk x ⟶ A)
    (κ : mk y ⟶ (functorPower (mapHomotopyCategory (suspension s)) n).obj A) : Prop :=
  ∃ (H : smallNerve.{u} (Fin (n + 1) × Fin (n + 1)) ⟶ C)
    (α : SSet.Homotopy E (smallNerveMap (position n) ≫ H))
    (g : mk x ⟶ mk (H.app _ (nerveEquiv.symm (AsSmall.up.obj (0, 0)))))
    (c' : mk (H.app _ (nerveEquiv.symm (AsSmall.up.obj (0, 0)))) ≅ A)
    (f : mk y ⟶ mk (H.app _ (nerveEquiv.symm (AsSmall.up.obj (Fin.last n, Fin.last n)))))
    (h : mk (H.app _ (nerveEquiv.symm (AsSmall.up.obj (Fin.last n, Fin.last n)))) =
      (functorPower (mapHomotopyCategory (suspension s)) n).obj
        (mk (H.app _ (nerveEquiv.symm (AsSmall.up.obj (0, 0)))))),
    IsSectionGrid s H ∧ IsComponent α (AsSmall.up.obj (Faces.whole n)) g ∧ g ≫ c'.hom = c ∧
      IsComponent α (AsSmall.up.obj (Faces.empty n)) f ∧
        κ = f ≫ eqToHom h ≫ (functorPower (mapHomotopyCategory (suspension s)) n).map c'.hom

namespace IsSuspensionCube

variable [C.Quasicategory] {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
  {E E' : smallNerve.{u} (Faces n) ⟶ C}

private theorem eq_whole {f : Faces n} (r : f ⟶ Faces.whole n) : f = Faces.whole n :=
  vertices_injective (((Finset.univ_subset_iff.1 (vertices_whole.symm.trans_subset
    (vertices_subset r)))).trans vertices_whole.symm)

/-- A suspension grid gives a suspension cube. -/
theorem of_isSectionGrid (hs : IsSuspensionSection s)
    {H : smallNerve.{u} (Fin (n + 1) × Fin (n + 1)) ⟶ C} (hH : IsSectionGrid s H) :
    IsSuspensionCube (smallNerveMap (position n) ≫ H) where
  isPointwiseLeftKan := isPointwiseLeftKan_position (hH.isPushoutSquare hs)
  isZero f h h' := by
    have e := hH.isZero _ _ (inf_ne_sup_compl (isNonempty_iff.1 h) fun e ↦
      h' (vertices_injective (e.trans vertices_whole.symm)))
    exact (congrArg (IsZero C) (app_smallNerveMap_comp (position n) H rfl)).mpr e

private theorem isFullInclusion : IsFullInclusion (smallFunctor.{u} (IsNonempty n).ι)
    (smallProperty (IsNonempty n)) :=
  isFullInclusion_smallFunctor (fun _ _ h ↦ ObjectProperty.FullSubcategory.ext h)
    fun d ↦ ⟨fun h ↦ ⟨⟨d, h⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.property⟩

/-- The whole simplex as a nonempty face. -/
private abbrev wholeFace (n : ℕ) : AsSmall.{u} (IsNonempty n).FullSubcategory :=
  AsSmall.up.obj ⟨Faces.whole n, Int.natCast_nonneg n⟩

private theorem eq_wholeFace (b : AsSmall.{u} (IsNonempty n).FullSubcategory)
    (r : b ⟶ wholeFace n) : b = wholeFace n :=
  ULift.ext (ObjectProperty.FullSubcategory.ext (eq_whole (ULift.down r).hom))

private theorem subsingleton : Subsingleton (wholeFace.{u} n ⟶ wholeFace n) :=
  ⟨fun _ _ ↦ ULift.ext (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))⟩

private theorem isFinal (hE : IsSuspensionCube E) (b : AsSmall.{u} (IsNonempty n).FullSubcategory)
    (hb : b ≠ wholeFace n) : LeanFormalizations.Quasicategories.IsFinal C
      (E.app _ (nerveEquiv.symm ((smallFunctor (IsNonempty n).ι).obj b))) :=
  (hE.isZero _ (ULift.down b).property fun h ↦
    hb (ULift.ext (ObjectProperty.FullSubcategory.ext h))).2

omit [C.Quasicategory] in
private theorem isComponent_position_iff {H H' : smallNerve.{u} (Fin (n + 1) × Fin (n + 1)) ⟶ C}
    (γ : SSet.Homotopy H H') {f : Faces n} {p : Fin (n + 1) × Fin (n + 1)}
    (h : (position n).obj f = p) {x y : C _⦋0⦌} (g : mk x ⟶ mk y) :
    IsComponent (homotopyPrecomp (smallNerveMap (position n)) γ) (AsSmall.up.obj f) g ↔
      IsComponent γ (AsSmall.up.obj p) g :=
  h ▸ isComponent_homotopyPrecomp_iff _ _ _ _

/-- The comparison is natural. Let `β` be a transformation of cubes with the component `u` at the
whole simplex and the component `l` at the empty face. -/
theorem comp_eq_comp (hs : IsSuspensionSection s) (hE : IsSuspensionCube E)
    {x y x' y' : C _⦋0⦌} {A A' : C.HomotopyCategory} {c : mk x ⟶ A} {c' : mk x' ⟶ A'}
    {κ : mk y ⟶ (functorPower (mapHomotopyCategory (suspension s)) n).obj A}
    {κ' : mk y' ⟶ (functorPower (mapHomotopyCategory (suspension s)) n).obj A'}
    (hκ : IsCubeComparison s E c κ) (hκ' : IsCubeComparison s E' c' κ') (β : SSet.Homotopy E E')
    {u : mk x ⟶ mk x'} {l : mk y ⟶ mk y'}
    (hu : IsComponent β (AsSmall.up.obj (Faces.whole n)) u)
    (hl : IsComponent β (AsSmall.up.obj (Faces.empty n)) l) {a : A ⟶ A'} (h : u ≫ c' = c ≫ a) :
    l ≫ κ' = κ ≫ (functorPower (mapHomotopyCategory (suspension s)) n).map a := by
  obtain ⟨H, α, g, c₁, f, k, hH, hg, rfl, hf, rfl⟩ := hκ
  obtain ⟨H', α', g', c₁', f', k', hH', hg', rfl, hf', rfl⟩ := hκ'
  obtain ⟨γ, hγ, hγ'⟩ := hH.exists_homotopy hs hH' rfl rfl (c₁.hom ≫ a ≫ c₁'.inv)
  have hγ₁ := (isComponent_position_iff γ position_whole _).2 hγ
  have hγ₂ := isComponent_app γ (AsSmall.up.obj (Fin.last n, Fin.last n))
  obtain ⟨δ, hδ⟩ := exists_homotopy_isComponent_comp α (homotopyPrecomp (smallNerveMap _) γ)
  obtain ⟨δ', hδ'⟩ := exists_homotopy_isComponent_comp β α'
  have h₁ : g ≫ c₁.hom ≫ a ≫ c₁'.inv = u ≫ g' := by
    rw [← cancel_mono c₁'.hom]
    simpa using h.symm
  have h₂ := isComponent_unique isFullInclusion hE.isPointwiseLeftKan eq_wholeFace subsingleton
    (of_isSectionGrid hs hH').isFinal (hδ _ hg hγ₁) (h₁ ▸ hδ' _ hu hg')
    (hδ _ hf ((isComponent_position_iff γ position_empty _).2 hγ₂)) (hδ' _ hl hf')
  have h₃ := hγ' _ k k' hγ₂
  refine (Category.assoc l f' _).symm.trans ((congrArg (· ≫ _) h₂.symm).trans ?_)
  refine (Category.assoc f _ _).trans ((congrArg (f ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans ?_)
  simp [← CategoryTheory.Functor.map_comp]

/-- The comparison and transformations out of a grid. Let `β` be a transformation from the diagram
`E` given by a suspension grid `H` to `E'` with the component `u` at the whole simplex and the
component `l` at the empty face. Then the composite of `l` and the comparison for `c'` is the
`n`-fold suspension of `u ≫ c'`. -/
theorem comp_eq_of_isSectionGrid (hs : IsSuspensionSection s)
    {H : smallNerve.{u} (Fin (n + 1) × Fin (n + 1)) ⟶ C} (hH : IsSectionGrid s H)
    (hE : E = smallNerveMap (position n) ≫ H) {z z' x' y' : C _⦋0⦌} {A' : C.HomotopyCategory}
    {c' : mk x' ⟶ A'}
    {κ' : mk y' ⟶ (functorPower (mapHomotopyCategory (suspension s)) n).obj A'}
    (hκ' : IsCubeComparison s E' c' κ')
    (β : SSet.Homotopy E E') {u : mk z ⟶ mk x'} {l : mk z' ⟶ mk y'}
    (hu : IsComponent β (AsSmall.up.obj (Faces.whole n)) u)
    (hl : IsComponent β (AsSmall.up.obj (Faces.empty n)) l) :
    ∃ h : mk z' = (functorPower (mapHomotopyCategory (suspension s)) n).obj (mk z),
      l ≫ κ' = eqToHom h ≫ (functorPower (mapHomotopyCategory (suspension s)) n).map (u ≫ c') := by
  subst hE
  obtain rfl := (app_smallNerveMap_comp (position n) H position_whole).symm.trans hu.ends_eq.1
  obtain rfl := (app_smallNerveMap_comp (position n) H position_empty).symm.trans hl.ends_eq.1
  have h := hH.mk_app_diagonal n n.lt_succ_self
  have h₁ := isComponent_refl (smallNerveMap (position n) ≫ H)
  have hκ : IsCubeComparison s (smallNerveMap (position n) ≫ H)
      (𝟙 (mk (H.app _ (nerveEquiv.symm (AsSmall.up.obj (0, 0)))))) (eqToHom h) := by
    refine ⟨H, .refl _, 𝟙 _, Iso.refl _, 𝟙 _, h, hH, ?_, Category.comp_id _, ?_, by simp⟩
    · exact app_smallNerveMap_comp (position n) H position_whole ▸
        h₁ (AsSmall.up.obj (Faces.whole n))
    · exact app_smallNerveMap_comp (position n) H position_empty ▸
        h₁ (AsSmall.up.obj (Faces.empty n))
  exact ⟨h, (of_isSectionGrid hs hH).comp_eq_comp hs hκ hκ' β hu hl (Category.id_comp _).symm⟩

/-- Every morphism `c` from the value at the whole simplex has a comparison. -/
theorem exists_isCubeComparison (hs : IsSuspensionSection s) (hE : IsSuspensionCube E)
    {A : C.HomotopyCategory}
    (c : mk (E.app _ (nerveEquiv.symm (AsSmall.up.obj (Faces.whole n)))) ⟶ A) :
    ∃ κ : mk (E.app _ (nerveEquiv.symm (AsSmall.up.obj (Faces.empty n)))) ⟶ _,
      IsCubeComparison s E c κ := by
  obtain ⟨z, rfl⟩ := A.mk_surjective
  obtain ⟨H, hH, rfl⟩ := hs.exists_isSectionGrid z n
  have hH' := of_isSectionGrid hs hH
  obtain ⟨α, hα⟩ := exists_homotopy_isComponent isFullInclusion hE.isPointwiseLeftKan eq_wholeFace
    subsingleton hH'.isFinal rfl (app_smallNerveMap_comp (position n) H position_whole) c
  have key {w : C _⦋0⦌} (hw : (smallNerveMap (position n) ≫ H).app (op ⦋0⦌)
      (nerveEquiv.symm (AsSmall.up.obj (Faces.empty n))) = w) :
      ∃ f : mk (E.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (Faces.empty n)))) ⟶ mk w,
        IsComponent α (AsSmall.up.obj (Faces.empty n)) f := by
    subst hw
    exact ⟨_, isComponent_app α _⟩
  obtain ⟨f, hf⟩ := key (app_smallNerveMap_comp (position n) H position_empty)
  exact ⟨_, H, α, c, Iso.refl _, f, hH.mk_app_diagonal n n.lt_succ_self, hH, hα,
    Category.comp_id c, hf, rfl⟩

/-- The comparison is unique. -/
theorem eq_of_isCubeComparison (hs : IsSuspensionSection s) (hE : IsSuspensionCube E)
    {x y : C _⦋0⦌} {A : C.HomotopyCategory} {c : mk x ⟶ A}
    {κ κ' : mk y ⟶ (functorPower (mapHomotopyCategory (suspension s)) n).obj A}
    (hκ : IsCubeComparison s E c κ) (hκ' : IsCubeComparison s E c κ') : κ = κ' := by
  have hβ := isComponent_refl E
  have ⟨_, α, g, _, f, _, _, hg, _, hf, _⟩ := hκ
  obtain ⟨rfl, -⟩ := hg.ends_eq
  obtain ⟨rfl, -⟩ := hf.ends_eq
  simpa using (hE.comp_eq_comp hs hκ hκ' _ (hβ _) (hβ _) (a := 𝟙 A) (by simp)).symm

/-- The comparison for an isomorphism is an isomorphism. -/
theorem isIso_of_isCubeComparison (hs : IsSuspensionSection s) (hE : IsSuspensionCube E)
    {x y : C _⦋0⦌} {A : C.HomotopyCategory} {c : mk x ⟶ A}
    {κ : mk y ⟶ (functorPower (mapHomotopyCategory (suspension s)) n).obj A}
    (hκ : IsCubeComparison s E c κ) (hc : IsIso c) : IsIso κ := by
  obtain ⟨H, α, g, c₁, f, k, hH, hg, rfl, hf, rfl⟩ := hκ
  have hH' := of_isSectionGrid hs hH
  have := IsIso.of_isIso_comp_right g c₁.hom
  have := isIso_of_isComponent isFullInclusion hE.isPointwiseLeftKan eq_wholeFace subsingleton
    hH'.isFinal hH'.isPointwiseLeftKan hE.isFinal hg this hf
  infer_instance

end IsSuspensionCube

end HigherAlgebra.Pointed
