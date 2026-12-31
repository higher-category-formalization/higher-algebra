module

public import HigherAlgebra.Stable.TStructure
public import HigherToposTheory.Chapter5.Localizations
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.TruncationPair
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence

/-!
# Objects in all degrees of a t-structure

Let `P` and `Q` be the two halves of a t-structure on a stable quasicategory `C`. We give a
criterion for an object that lies in `shift P n` for all `n` to be zero. The truncations of such an
object vanish. So the object is zero if the truncations are the values of an equivalence from `C` to
a full subcategory of a functor quasicategory. This is the case for a left complete t-structure.
-/

public section

open CategoryTheory HigherAlgebra.Pointed HigherToposTheory Opposite MonoidalClosed
open MonoidalCategory SemiCartesianMonoidalCategory
open CartesianMonoidalCategory (lift)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open LeanFormalizations.Quasicategories (IsZero)
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

/-- Let `θ` be an equivalence from `C` to a full subcategory of the functor quasicategory
`Fun(K, C)`, where the vertices of `K` are the values of a family `v` over the integers. Let `η` be
a transformation from the constant functors to `θ` whose component at `v n` and `x` is a truncation
of `x` to `shift Q (-n)`. Then every object that lies in `shift P n` for all `n` is zero. -/
theorem IsTStructure.isZero_of_forall_shift (hC : IsStable C) (h : IsTStructure P Q) {K : SSet.{u}}
    {R : ObjectProperty ((ihom K).obj C).HomotopyCategory}
    {θ : C ⟶ (fullSubcategory ((ihom K).obj C) R : SSet.{u})} (hθ : SSet.categoricalEquivalences θ)
    (η : SSet.Homotopy (snd K C) (uncurry (θ ≫ (fullSubcategory ((ihom K).obj C) R).ι)))
    {v : ℤ → K _⦋0⦌} (hv : Function.Surjective v)
    (hη : ∀ n x, IsLocalizationMorphism (shift Q (-n))
      (lift (SSet.const (v n, x)) (𝟙 Δ[1]) ≫ η.h)) {x : C _⦋0⦌}
    (hx : ∀ n, shift P n (mk x)) : IsZero C x := by
  let T := θ ≫ (fullSubcategory ((ihom K).obj C) R).ι
  have hloc (x n) : ∃ f : Edge x ((evalAtVertex (v n) C).app (op ⦋0⦌) (T.app (op ⦋0⦌) x)),
      IsLocalizationMorphism (shift Q (-n)) (SSet.yonedaEquiv.symm f.edge) := by
    have e : (evalAtVertex (v n) C).app (op ⦋0⦌) (T.app (op ⦋0⦌) x) =
        (uncurry T).app (op ⦋0⦌) (v n, x) := by
      obtain ⟨g, hg⟩ := (SSet.functionSpaceVertexEquiv K C).surjective (T.app (op ⦋0⦌) x)
      rw [PresheafToposCotensors.uncurry_app_vertex, ← hg, Equiv.symm_apply_apply,
        evalAtVertex_app_functionSpaceVertexEquiv]
    rw [e]
    exact ⟨homEdge η (v n, x), (homEdge_yoneda η _).symm ▸ hη n x⟩
  -- The values of `T` at such an object are zero.
  have key {y : C _⦋0⦌} (hy : ∀ n, shift P n (mk y)) (n : ℤ) :
      IsZero C ((evalAtVertex (v n) C).app (op ⦋0⦌) (T.app (op ⦋0⦌) y)) := by
    obtain ⟨f, hf⟩ := hloc y n
    have hQ := ((isLocalizationMorphism_iff_isIso_precompose_edge _ f).1 hf).1
    have := (h.isTruncationPair_add_one hC (-n)).subsingleton_hom (hy _) hQ
    exact hC.isZero_of_subsingleton ⟨fun a b ↦
      (hf.bijective_homMk_comp hQ).1 (Subsingleton.elim _ _)⟩
  obtain ⟨z, hz⟩ := hC.1
  have hz' (n : ℤ) : shift P n (mk z) := by
    exact ((h.isTruncationPair hC n).left_iff hC).2 fun b _ ↦
      ⟨hom_ext_of_isZero_left hz⟩
  obtain ⟨e⟩ := nonempty_edge_of_isZero_right hz x
  have : IsIso ((mapHomotopyCategory T).map (homMk e)) := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff _).2 fun k ↦ ?_
    obtain ⟨n, rfl⟩ := hv k
    have h₁ := key hx n
    have h₂ := key hz' n
    obtain ⟨g⟩ := nonempty_edge_of_isZero_left h₂ ((evalAtVertex (v n) C).app (op ⦋0⦌) (T.app _ x))
    exact ⟨homMk g, hom_ext_of_isZero_left h₁ _ _, hom_ext_of_isZero_left h₂ _ _⟩
  have : (mapHomotopyCategory T).ReflectsIsomorphisms := by
    have hE := SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hθ
    obtain ⟨hι⟩ := (isFullyFaithful_fullSubcategory_ι R).ordinary
    have := hι.full
    have := hι.faithful
    rw [show mapHomotopyCategory T = mapHomotopyCategory θ ⋙ mapHomotopyCategory _ from
      congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)]
    have : (mapHomotopyCategory θ).IsEquivalence := hE
    infer_instance
  have := isIso_of_reflects_iso (homMk e) (mapHomotopyCategory T)
  exact isZero_of_nonempty_iso hz ⟨(asIso (homMk e)).symm⟩

end HigherAlgebra.Stable
