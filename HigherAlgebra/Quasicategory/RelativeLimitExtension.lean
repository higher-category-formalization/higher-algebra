module

public import HigherAlgebra.Quasicategory.RelativeLimit
public import LeanFormalizations.Quasicategories.SimplicialJoin
import HigherToposTheory.Chapter2.CartesianEdges
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.IteratedOvercategoryRelative
import LeanFormalizations.Quasicategories.SuffixPointJoinHorn
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
-- The boundary pushout in all dimensions, the relative cell lifting
-- criterion and the formula for the right endpoint are private.
import all HigherAlgebra.Fibrations.RelativeInitialVertices
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
import all HigherToposTheory.Chapter6.SphereFamilyEvaluation

/-!
# Extending a family of cones from a relative limit

Suppose a monomorphism `i : U ⟶ A` covers the vertices of `A`, and each
missing simplex ends at the image of a fixed vertex `v` of `U`. A family
of cones on a diagram of shape `D`, parametrized by `U`, extends over
`A` above a prescribed base diagram if its cone at `v` is a relative limit.

This is the last step of the prism argument in Higher Algebra, B.1.9.
The join adjunction makes the distinguished cone a vertex in an
overcategory. Its relative limit property supplies boundary fillers
for cells ending at this vertex. No inner fibration assumption is needed
for this extension or for reindexing a relative limit by an isomorphism.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Quasicategory

variable {U A D D' W S : SSet.{u}}

section Reindex

open HigherToposTheory (simplicialJoin simplicialJoinBifunctor simplicialJoinInr
  simplicialJoinInr_naturality simplicialOvercategoryRelativeComparisonIsoShared
  trivialKanFibrations_eq_rlp_monomorphisms)
open LeanFormalizations.Quasicategories (leftJoinExtensionsRelativeComparisonIsoOfReindex)

/-- Relative limits are unchanged by an isomorphism of the indexing simplicial set. -/
public theorem isRelativeLimitDiagram_of_reindexIso (e : D' ⟶ D) [IsIso e] (p : W ⟶ S)
    (a : simplicialJoin (Δ[0] : SSet.{u}) D ⟶ W) (h : IsRelativeLimitDiagram p a) :
    IsRelativeLimitDiagram p
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e) ≫ a) := by
  let P := (Δ[0] : SSet.{u})
  let b := simplicialJoinBifunctor.map (𝟙 P ×ₘ e)
  let i := simplicialJoinInr P D'
  let j := simplicialJoinInr P D
  have t := (isRelativeLimitDiagram_iff p a).mp h
  apply (isRelativeLimitDiagram_iff p (b ≫ a)).mpr
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at t ⊢
  have : IsIso b := (simplicialJoinBifunctor.mapIso ((Iso.refl P).prod (asIso e))).isIso_hom
  have r := leftJoinExtensionsRelativeComparisonIsoOfReindex e b i j
    (simplicialJoinInr_naturality (𝟙 P) e).symm (b ≫ a) a rfl p
  exact ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (simplicialOvercategoryRelativeComparisonIsoShared j a p ≪≫ r ≪≫
      (simplicialOvercategoryRelativeComparisonIsoShared i (b ≫ a) p).symm)).mp t

end Reindex

open LeanFormalizations.Quasicategories

/-- Transport a commuting square on joins through the overcategory adjunction. -/
private theorem joinSquare (i : U ⟶ A) (p : W ⟶ S) (d : D ⟶ W)
    (a : (simplicialJoinUnderRight D).obj U ⟶ Under.mk d)
    (b : (simplicialJoinUnderRight D).obj A ⟶ Under.mk (d ≫ p))
    (h : a.right ≫ p = simplicialJoinBifunctor.map (i ×ₘ 𝟙 D) ≫ b.right) :
    let L := simplicialJoinUnderRightAdjunction D
    (L.homEquiv _ _ a) ≫ leftJoinExtensionsPostcomp d p = i ≫ (L.homEquiv _ _ b) := by
  dsimp only
  rw [leftJoinExtensionsPostcomp_homEquiv,
    ← (simplicialJoinUnderRightAdjunction D).homEquiv_naturality_left i b]
  exact congrArg ((simplicialJoinUnderRightAdjunction D).homEquiv U _) (Under.UnderMorphism.ext h)

private theorem lift_of_joinSquare (i : U ⟶ A) (p : W ⟶ S) (d : D ⟶ W)
    (a : (simplicialJoinUnderRight D).obj U ⟶ Under.mk d)
    (b : (simplicialJoinUnderRight D).obj A ⟶ Under.mk (d ≫ p))
    (l : A ⟶ leftJoinExtensions d)
    (he : i ≫ l = (simplicialJoinUnderRightAdjunction D).homEquiv _ _ a)
    (hp : l ≫ leftJoinExtensionsPostcomp d p =
      (simplicialJoinUnderRightAdjunction D).homEquiv _ _ b) :
    let m := ((simplicialJoinUnderRightAdjunction D).homEquiv A (Under.mk d)).symm l
    simplicialJoinBifunctor.map (i ×ₘ 𝟙 D) ≫ m.right = a.right ∧ m.right ≫ p = b.right := by
  let L := simplicialJoinUnderRightAdjunction D
  let m := (L.homEquiv A (Under.mk d)).symm l
  have h : L.homEquiv A (Under.mk d) m = l := (L.homEquiv A (Under.mk d)).apply_symm_apply l
  have e : (simplicialJoinUnderRight D).map i ≫ m = a := by
    apply (L.homEquiv U (Under.mk d)).injective
    exact (L.homEquiv_naturality_left i m).trans ((congrArg (i ≫ ·) h).trans he)
  have t : m ≫ Under.homMk (U := Under.mk d) (V := Under.mk (d ≫ p)) p rfl = b := by
    apply (L.homEquiv A (Under.mk (d ≫ p))).injective
    exact (leftJoinExtensionsPostcomp_homEquiv d p m).symm.trans
      ((congrArg (· ≫ leftJoinExtensionsPostcomp d p) h).trans hp)
  exact ⟨congrArg Under.Hom.right e, congrArg Under.Hom.right t⟩

/-- A relative limit is a relatively final vertex of the overcategory. -/
private theorem rlp_relativeProjection (d : D ⟶ W) (p : W ⟶ S)
    (x : (leftJoinExtensions d) _⦋0⦌)
    (h : IsRelativeLimitDiagram p (overcategoryConeDiagram d x)) :
    (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRelativeProjection
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _) (leftJoinExtensionsPostcomp d p)) := by
  have t := (isRelativeLimitDiagram_iff p _).mp h
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at t
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    ((HigherToposTheory.simplicialOvercategoryRelativeComparisonIsoShared
      (simplicialJoinInr (Δ[0] : SSet.{u}) D) (overcategoryConeDiagram d x) p) ≪≫
       (iteratedRelativeProjectionIso d p x).symm)).mp t

/-- The relative projection at x solves a boundary problem whose last vertex is x.
Use the pushout description of the simplex boundary, also in dimension one. -/
private theorem exists_boundary_lift_of_relativeProjection (p : W ⟶ S) (x : W _⦋0⦌)
    (hx : (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRelativeProjection
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ W) p))
    (n : ℕ) (a : (∂Δ[n + 1] : SSet.{u}) ⟶ W) (b : (Δ[n + 1] : SSet.{u}) ⟶ S)
    (h : a ≫ p = (boundary (n + 1)).ι ≫ b) (ha : a.app (op ⦋0⦌) (boundaryLastVertex n) = x) :
    ∃ l, (boundary (n + 1)).ι ≫ l = a ∧ l ≫ p = b := by
  let P := (Δ[0] : SSet.{u})
  let I := (∂Δ[n] : SSet.{u})
  let K := (Δ[n] : SSet.{u})
  let i := (boundary.{u} n).ι
  let d := (SSet.const x : P ⟶ W)
  let e := simplicialJoinStdIso.{u} n 0
  let L := simplicialJoinUnderRightAdjunction P
  have po' : ∃ (α : simplicialJoin I P ⟶ ∂Δ[n + 1]) (β : K ⟶ ∂Δ[n + 1]),
      IsPushout (simplicialJoinInl I P) i α β ∧
      α ≫ (boundary (n + 1)).ι = simplicialJoinBifunctor.map (i ×ₘ 𝟙 P) ≫ e.hom ∧
      β ≫ (boundary (n + 1)).ι = stdSimplex.δ (Fin.last (n + 1)) :=
    Fibrations.exists_boundary_pushout n
  obtain ⟨α, β, po, hα, hβ⟩ := po'
  have tip0 : simplicialJoinInr K P ≫ e.hom =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) :=
    HigherToposTheory.simplicialJoinInr_stdIso n
  have tip : simplicialJoinInr I P ≫ α ≫ a = d := by
    have t : simplicialJoinInr I P ≫ α = SSet.const (boundaryLastVertex n) := by
      apply (cancel_mono (boundary (n + 1)).ι).mp
      rw [Category.assoc, hα, ← Category.assoc, simplicialJoinInr_naturality,
        Category.id_comp, tip0, SSet.const_comp]
      rfl
    rw [← Category.assoc, t, SSet.const_comp, ha]
  let f : (simplicialJoinUnderRight P).obj I ⟶ Under.mk d :=
    Under.homMk (α ≫ a) tip
  let g : (simplicialJoinUnderRight P).obj K ⟶ Under.mk (d ≫ p) :=
    Under.homMk (e.hom ≫ b) (by
      change simplicialJoinInr K P ≫ e.hom ≫ b = d ≫ p
      rw [← tip, Category.assoc, Category.assoc, h, ← Category.assoc α, hα,
        Category.assoc, ← Category.assoc (simplicialJoinInr I P), simplicialJoinInr_naturality,
        Category.id_comp])
  have hfg := joinSquare i p d f g (by
    change (α ≫ a) ≫ p = _ ≫ e.hom ≫ b
    rw [Category.assoc, h, ← Category.assoc, hα, Category.assoc])
  let F : I ⟶ leftJoinExtensions d := L.homEquiv I (Under.mk d) f
  let G : K ⟶ leftJoinExtensions (d ≫ p) := L.homEquiv K (Under.mk (d ≫ p)) g
  have hb : (β ≫ a) ≫ p = G ≫ leftJoinExtensionsProjection (d ≫ p) := by
    refine Eq.trans ?_ (simplicialJoinUnderRight_homEquiv_projection g).symm
    change (β ≫ a) ≫ p = simplicialJoinInl K P ≫ e.hom ≫ b
    rw [Category.assoc, h, ← Category.assoc, hβ, ← Category.assoc,
      suffixPointJoinStdIso_base]
  let q := leftJoinExtensionsRelativeProjection d p
  let t := pullback.lift (β ≫ a) G hb
  have sq : CommSq F i q t := by
    constructor
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst,
        leftJoinExtensionsRelativeProjection_fst]
      exact (simplicialJoinUnderRight_homEquiv_projection f).trans (po.w_assoc a)
    · rw [Category.assoc, Category.assoc, pullback.lift_snd,
        leftJoinExtensionsRelativeProjection_snd]
      exact hfg
  have : sq.HasLift := (hx _ inferInstance).sq_hasLift sq
  let l : K ⟶ leftJoinExtensions d := sq.lift
  have lr : l ≫ leftJoinExtensionsPostcomp d p = G := by
    rw [← leftJoinExtensionsRelativeProjection_snd, ← Category.assoc, sq.fac_right,
      pullback.lift_snd]
  obtain ⟨hl, hp⟩ := lift_of_joinSquare i p d f g l sq.fac_left lr
  let m := (L.homEquiv K (Under.mk d)).symm l
  have lm : L.homEquiv K (Under.mk d) m = l := (L.homEquiv K (Under.mk d)).apply_symm_apply l
  have lb : simplicialJoinInl K P ≫ m.right = β ≫ a := by
    refine (simplicialJoinUnderRight_homEquiv_projection m).symm.trans ?_
    refine (congrArg (· ≫ leftJoinExtensionsProjection d) lm).trans ?_
    rw [← leftJoinExtensionsRelativeProjection_fst d p, ← Category.assoc, sq.fac_right,
      pullback.lift_fst]
  let j : simplicialJoin K P ⟶ W := m.right
  refine ⟨e.inv ≫ j, po.hom_ext ?_ ?_, ?_⟩
  · rw [← Category.assoc, hα, Category.assoc, Iso.hom_inv_id_assoc]
    exact hl
  · rw [← Category.assoc, hβ, ← suffixPointJoinStdIso_base, Category.assoc,
      Iso.hom_inv_id_assoc]
    exact lb
  · rw [Category.assoc, Iso.inv_comp_eq]
    exact hp

/-- A map on `U ⋆ D` extends to `A ⋆ D` over a given base diagram if every
missing cell of `A` ends at the image of a vertex `v` of `U` whose cone on
`D` is a relative limit. The vertex-surjectivity condition covers the
zero-dimensional cells. -/
public theorem exists_extension_join_of_relativeLimit_at_lastVertex
    (i : U ⟶ A) [Mono i] (p : W ⟶ S) (b : simplicialJoin A D ⟶ S)
    (a : simplicialJoin U D ⟶ W) (h : a ≫ p = simplicialJoinBifunctor.map (i ×ₘ 𝟙 D) ≫ b)
    (onto : Function.Surjective (i.app (op ⦋0⦌))) (v : U _⦋0⦌)
    (last : ∀ (n : ℕ) (σ : (Δ[n + 1] : SSet.{u}) ⟶ A),
      SSet.yonedaEquiv σ ∉ Set.range (i.app _) →
        i.app (op ⦋0⦌) v = σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))))
    (hl : IsRelativeLimitDiagram p (K := D)
      (simplicialJoinBifunctor.map ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ 𝟙 D) ≫ a)) :
    ∃ l, simplicialJoinBifunctor.map (i ×ₘ 𝟙 D) ≫ l = a ∧ l ≫ p = b := by
  let d := simplicialJoinInr U D ≫ a
  let f : (simplicialJoinUnderRight D).obj U ⟶ Under.mk d := Under.homMk a rfl
  let g : (simplicialJoinUnderRight D).obj A ⟶ Under.mk (d ≫ p) :=
    Under.homMk b (by
      change simplicialJoinInr A D ≫ b = (simplicialJoinInr U D ≫ a) ≫ p
      rw [Category.assoc, h, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp])
  let L := simplicialJoinUnderRightAdjunction D
  let F : U ⟶ leftJoinExtensions d := L.homEquiv _ _ f
  let G : A ⟶ leftJoinExtensions (d ≫ p) := L.homEquiv _ _ g
  let q := leftJoinExtensionsPostcomp d p
  let x := F.app (op ⦋0⦌) v
  have hc : IsRelativeLimitDiagram p (overcategoryConeDiagram d x) := by
    have he : overcategoryConeDiagram d x =
        simplicialJoinBifunctor.map ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ 𝟙 D) ≫ a := by
      have hv := simplicialJoinUnderRight_homEquiv_app_right f (op ⦋0⦌) v
      rw [SSet.yonedaEquiv_symm_zero] at hv
      exact (overcategoryConeDiagram_eq_right d x).trans hv
    erw [he]
    exact hl
  have hx := rlp_relativeProjection d p x hc
  -- Apply the relative cell criterion to the transposed square.
  let sq : CommSq F i q G := ⟨joinSquare i p d f g h⟩
  have : sq.HasLift := by
    refine HigherToposTheory.hasLift_of_lastVertices_of_cells sq (· = x) 0 onto
      (fun n _ ↦ Nat.zero_le n) ?_ ?_
    · intro n c
      refine ⟨v, last n c.map ?_, rfl⟩
      rw [relativeCellComplexOfMono.Cell.map, Equiv.apply_symm_apply]
      exact c.notMem
    · intro n _ a' b' s ha
      obtain ⟨l, he, hp⟩ := exists_boundary_lift_of_relativeProjection q x hx n a' b' s.w ha
      exact ⟨⟨l, he, hp⟩⟩
  exact ⟨((L.homEquiv A (Under.mk d)).symm sq.lift).right,
    lift_of_joinSquare i p d f g sq.lift sq.fac_left sq.fac_right⟩

end HigherAlgebra.Quasicategory
