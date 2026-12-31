module

public import HigherAlgebra.Limits.RestrictionAlongInclusion
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.Hypercoverings
import HigherToposTheory.Chapter6.RightKanExtensionLocality
import HigherToposTheory.Chapter7.AbelianSheafCohomology
-- Homotopies are identified with edges of the simplicial set of maps as in the proof there.
import all HigherAlgebra.Limits.KanExtensionHomotopies
-- The definition of `simplicialHomotopyOfCylinder` is not exposed.
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Transformations that are given on a sieve

Let `F` and `G` be functors from the nerve of a category `D` to a quasicategory. Suppose that `F` is
a left Kan extension of its restriction to a full subcategory `A`. Let `T` be a full subcategory of
`A` such that every object of `A` with a map to an object of `T` is in `T`, and suppose that the
values of `G` at the objects of `A` outside `T` are final. Then every transformation from `F` to `G`
on `T` extends to `D`. For the proof we note that the restriction of `G` to `A` is a right Kan
extension of its restriction to `T`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Nerve
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open LeanFormalizations.Quasicategories (IsFinal simplicialHomotopyOfCylinder)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

private theorem exists_extension_right {B C : SSet.{u}} [B.Quasicategory] [C.Quasicategory]
    {P : ObjectProperty B.HomotopyCategory} {F G : B ⟶ C} (hG : IsPointwiseRightKan P G)
    (H₀ : SSet.Homotopy ((fullSubcategory B P).ι ≫ F) ((fullSubcategory B P).ι ≫ G)) :
    ∃ H : SSet.Homotopy F G, (fullSubcategory B P).ι ▷ Δ[1] ≫ H.h = H₀.h := by
  have := quasicategory_ihom B C
  have := quasicategory_ihom (fullSubcategory B P : SSet.{u}) C
  let p := (pre (fullSubcategory B P).ι).app C
  obtain ⟨e₀, he₀⟩ := exists_edge H₀
  let d : Edge (p.app _ (functionSpaceVertexEquiv _ C F))
      (p.app _ (functionSpaceVertexEquiv _ C G)) :=
    .mk e₀.edge (e₀.src_eq.trans (functionSpaceVertexEquiv_pre _ _).symm)
      (e₀.tgt_eq.trans (functionSpaceVertexEquiv_pre _ _).symm)
  obtain ⟨φ, hφ⟩ := (bijective_mapHomotopyCategory_pre_of_isPointwiseRightKan P F G hG).2 (homMk d)
  obtain ⟨e, rfl⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ
  have : InnerFibration p := ((quasicategoryIsofibrations_iff _).1
    (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_pre_of_mono _ C)).1
  obtain ⟨e', he', -⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_representative_of_innerFibration p e d hφ
  obtain ⟨H, hH⟩ := exists_homotopy e'
  refine ⟨H, ?_⟩
  rw [hH, ← uncurry_pre_app, yonedaEquiv_symm_comp]
  refine (congrArg (fun z : Edge _ _ ↦ uncurry (SSet.yonedaEquiv.symm z.edge)) he').trans ?_
  exact (congrArg uncurry he₀).trans (uncurry_curry _)

variable {T A D : Type u} [SmallCategory T] [SmallCategory A] [SmallCategory D] {C : SSet.{u}}
  [C.Quasicategory]

/-- Let `T` be a sieve in `A`, and suppose that the values of `G` outside `T` are final. Then every
transformation from `F` to `G` on `T` extends to `A`. -/
private theorem exists_homotopy_of_isFinal {F G : nerve A ⟶ C} {k : T ⥤ A}
    {Q : ObjectProperty (nerve A).HomotopyCategory} (hk : IsFullInclusion k Q)
    (hQ : ∀ {a b : A}, (a ⟶ b) → objectsOf Q b → objectsOf Q a)
    (hG : ∀ a, ¬ objectsOf Q a → IsFinal C (G.app _ (nerveVertex a)))
    (H₀ : SSet.Homotopy (nerveMap k ≫ F) (nerveMap k ≫ G)) :
    ∃ H : SSet.Homotopy F G, nerveMap k ▷ Δ[1] ≫ H.h = H₀.h := by
  obtain ⟨e, -, he⟩ := hk.exists_iso_fullSubcategory
  have hG' : IsPointwiseRightKan Q G := isPointwiseRightKan_of_isFinal Q G
    (fun {x y} f hy ↦ by
      obtain ⟨x, rfl⟩ := nerveVertex_surjective x
      obtain ⟨y, rfl⟩ := nerveVertex_surjective y
      exact hQ (nerve.homEquiv f) hy)
    fun x hx ↦ by
      obtain ⟨x, rfl⟩ := nerveVertex_surjective x
      exact hG x hx
  have hi (x : (Δ[1] : SSet.{u}) _⦋0⦌) : lift (𝟙 _) (SSet.const x) ≫ e.inv ▷ Δ[1] ≫ H₀.h =
    e.inv ≫ lift (𝟙 _) (SSet.const x) ≫ H₀.h := rfl
  obtain ⟨H, hH⟩ := exists_extension_right (F := F) hG' (simplicialHomotopyOfCylinder
    (e.inv ▷ Δ[1] ≫ H₀.h)
    ((hi _).trans ((congrArg (e.inv ≫ ·) H₀.h₀).trans
      ((Iso.inv_comp_eq e).2 (congrArg (· ≫ _) he).symm)))
    ((hi _).trans ((congrArg (e.inv ≫ ·) H₀.h₁).trans
      ((Iso.inv_comp_eq e).2 (congrArg (· ≫ _) he).symm))))
  refine ⟨H, ?_⟩
  refine (congrArg (· ▷ (Δ[1] : SSet.{u}) ≫ H.h) he).symm.trans ?_
  rw [comp_whiskerRight, Category.assoc, hH]
  exact hom_inv_whiskerRight_assoc e _ _

/-- Let `F` be a left Kan extension of its restriction to the full subcategory `A`, and let `T` be a
sieve in `A` such that the values of `G` at the objects of `A` outside `T` are final. Then every
transformation from `F` to `G` on `T` extends to `D`. -/
theorem IsFullInclusion.exists_homotopy_of_isFinal {F G : nerve D ⟶ C} {j : A ⥤ D}
    {P : ObjectProperty (nerve D).HomotopyCategory} (h : IsFullInclusion j P)
    (hF : IsPointwiseLeftKan P F) {k : T ⥤ A} {Q : ObjectProperty (nerve A).HomotopyCategory}
    (hk : IsFullInclusion k Q) (hQ : ∀ {a b : A}, (a ⟶ b) → objectsOf Q b → objectsOf Q a)
    (hG : ∀ a, ¬ objectsOf Q a → IsFinal C (G.app _ (nerveVertex (j.obj a))))
    (H₀ : SSet.Homotopy (nerveMap (k ⋙ j) ≫ F) (nerveMap (k ⋙ j) ≫ G)) :
    ∃ H : SSet.Homotopy F G, nerveMap (k ⋙ j) ▷ Δ[1] ≫ H.h = H₀.h := by
  have hj (a : A) : (nerveMap j).app (op ⦋0⦌) (nerveVertex a) = nerveVertex (j.obj a) :=
    AbelianSheafCohomology.nerveMap_app_nerveVertex j a
  obtain ⟨H₁, h₁⟩ := Limits.exists_homotopy_of_isFinal (F := nerveMap j ≫ F)
    (G := nerveMap j ≫ G) hk hQ (fun a ha ↦ (congrArg (fun x ↦ IsFinal C (G.app (op ⦋0⦌) x))
      (hj a)).mpr (hG a ha)) H₀
  obtain ⟨H, h₂⟩ := h.exists_homotopy hF H₁
  exact ⟨H, by rw [← h₁, ← h₂]; rfl⟩

end HigherAlgebra.Limits
