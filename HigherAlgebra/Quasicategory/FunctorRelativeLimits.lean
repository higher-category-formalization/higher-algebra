module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherAlgebra.Limits.ProductDiagrams
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimitPrism
import HigherAlgebra.Quasicategory.RelativeLimitExtension
-- Reuse the lifting criterion and the joined-boundary pushout for arbitrary simplicial shapes.
import all HigherAlgebra.MarkedSimplicialSet.MarkedCones
import all HigherAlgebra.Operad.SmashWeakEquivalences
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundary

/-!
# Pointwise relative limits in functor categories

The sufficient direction of Lemma 3.2.2.9(2) in
[Higher Algebra, pp. 362–363](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=362) applies
to the arrow categories in Proposition 2.2.4.4. The parameter and indexing shape are arbitrary
simplicial sets, and the base diagram may vary with the parameter.

We use the lifting argument directly. A relative limit test amounts to extending a map
on a joined boundary while fixing its image in the base. Over a parameter vertex the
given relative limit solves this problem. The joined prism extension supplies the
compatible lifts over positive-dimensional parameter simplices. The projection of the
space of solutions to the parameter is therefore a trivial Kan fibration and has a section.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (simplicialJoin simplicialJoinBifunctor simplicialJoinInl simplicialJoinInr
  simplicialJoinAssocIso simplicialLeftCone evalAtVertex
  JoinLiftingProblem trivialKanFibrations)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram boundaryFamilyComparison)
open HigherAlgebra.SimplicialSet.JoinPrism
open HigherAlgebra.Operad (boundaryTipMap boundaryTipMap_comp_ι boundary_last_vertex
  joinSuccIso exists_joinBoundary_pushout)
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

variable {K X S E : SSet.{u}}

-- The solutions of a lifting problem with parameters form a simplicial set over E.
-- Boundary lifts over each simplex of E make this projection a trivial Kan fibration.
set_option backward.isDefEq.respectTransparency false in
private theorem exists_family_lift {A B : SSet.{u}} (j : A ⟶ B) (p : X ⟶ S)
    (a : A ⊗ E ⟶ X) (b : B ⊗ E ⟶ S) (h : a ≫ p = j ▷ E ≫ b)
    (fillers : ∀ (m : ℕ) (d : (Δ[m] : SSet.{u}) ⟶ E) (f : B ⊗ (∂Δ[m] : SSet.{u}) ⟶ X),
      f ≫ p = B ◁ (boundary m).ι ≫ B ◁ d ≫ b →
      j ▷ (∂Δ[m] : SSet.{u}) ≫ f = A ◁ (boundary m).ι ≫ A ◁ d ≫ a →
      ∃ l : B ⊗ (Δ[m] : SSet.{u}) ⟶ X,
        l ≫ p = B ◁ d ≫ b ∧ B ◁ (boundary m).ι ≫ l = f ∧ j ▷ Δ[m] ≫ l = A ◁ d ≫ a) :
    ∃ l : B ⊗ E ⟶ X, j ▷ E ≫ l = a ∧ l ≫ p = b := by
  let Q := boundaryFamilyComparison j p
  have hab : curry a ≫ (ihom A).map p = curry b ≫ (pre j).app S := by
    rw [← curry_natural_right, curry_pre_app, h]
  let z : E ⟶ Q.pt := Q.isPullback.lift (curry a) (curry b) hab
  have hz₁ : z ≫ Q.fst = curry a := Q.isPullback.lift_fst _ _ _
  have hz₂ : z ≫ Q.snd = curry b := Q.isPullback.lift_snd _ _ _
  have hπ₁ : Q.π ≫ Q.fst = (pre j).app X := Q.π_fst
  have hπ₂ : Q.π ≫ Q.snd = (ihom B).map p := Q.π_snd
  have eq {T : SSet.{u}} (g : T ⟶ (ihom B).obj X) (d : T ⟶ E) :
      g ≫ Q.π = d ≫ z ↔
        j ▷ T ≫ uncurry g = A ◁ d ≫ a ∧ uncurry g ≫ p = B ◁ d ≫ b := by
    constructor
    · intro e
      constructor
      · rw [← uncurry_pre_app, ← hπ₁, ← Category.assoc, e, Category.assoc, hz₁,
          uncurry_natural_left, uncurry_curry]
      · rw [← uncurry_natural_right, ← hπ₂, ← Category.assoc, e, Category.assoc, hz₂,
          uncurry_natural_left, uncurry_curry]
    · rintro ⟨ha, hb⟩
      apply Q.isPullback.hom_ext
      · rw [Category.assoc, hπ₁, Category.assoc, hz₁]
        apply uncurry_injective
        rw [uncurry_pre_app, uncurry_natural_left, uncurry_curry, ha]
      · rw [Category.assoc, hπ₂, Category.assoc, hz₂]
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, hb]
  have tr : trivialKanFibrations (pullback.snd Q.π z) := by
    rw [HigherToposTheory.trivialKanFibrations_iff]
    intro m
    refine ⟨fun {t d} sq ↦ ?_⟩
    let i := (boundary.{u} m).ι
    let g := t ≫ pullback.fst Q.π z
    have hg : g ≫ Q.π = (i ≫ d) ≫ z := by
      unfold g
      rw [Category.assoc, pullback.condition, ← Category.assoc, sq.w]
    obtain ⟨ha, hb⟩ := (eq g _).1 hg
    rw [whiskerLeft_comp, Category.assoc] at ha hb
    obtain ⟨l, hl, hi, hj⟩ := fillers m d (uncurry g) hb ha
    have hc : curry l ≫ Q.π = d ≫ z := (eq _ _).2 (by rw [uncurry_curry]; exact ⟨hj, hl⟩)
    refine CommSq.HasLift.mk' ⟨pullback.lift (curry l) d hc, ?_, pullback.lift_snd _ _ _⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← curry_natural_left, hi, curry_uncurry]
    · rw [Category.assoc, pullback.lift_snd, sq.w]
  obtain ⟨s, hs⟩ := HigherToposTheory.exists_section_of_trivialKanFibrations tr
  have t : (s ≫ pullback.fst Q.π z) ≫ Q.π = 𝟙 E ≫ z := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs]
  exact ⟨_, by simpa only [whiskerLeft_id, Category.id_comp] using (eq _ _).1 t⟩

-- The two pieces of a relative comparison lift glue to a joined boundary.
private theorem of_boundary_lifts (p : X ⟶ S) (c : simplicialLeftCone K ⟶ X)
    (h : ∀ (n : ℕ) (a : simplicialJoin (∂Δ[n + 1] : SSet.{u}) K ⟶ X)
      (b : simplicialJoin (Δ[n + 1] : SSet.{u}) K ⟶ S),
      a ≫ p = simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 K) ≫ b →
      boundaryTipMap n K ≫ a = c →
      ∃ l : simplicialJoin (Δ[n + 1] : SSet.{u}) K ⟶ X,
        simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 K) ≫ l = a ∧ l ≫ p = b) :
    IsRelativeLimitDiagram p c := by
  refine (isRelativeLimitDiagram_iff p c).2
    ((HigherAlgebra.MarkedOver.trivialKanFibrations_relativeComparison_iff_hasLift _ _ _).2 ?_)
  change ∀ (n : ℕ) (P : JoinLiftingProblem (boundary n).ι
    (simplicialJoinInr (Δ[0] : SSet.{u}) K) p),
    simplicialJoinInr _ (simplicialJoin (Δ[0] : SSet.{u}) K) ≫ P.left = c → P.HasLift
  intro n P hc
  -- Glue the two parts of the lifting problem along ∂Δ[n] ⋆ K.
  obtain ⟨α, β, sq, hα, hβ, ht⟩ := exists_joinBoundary_pushout n K
  let left := (simplicialJoinAssocIso (∂Δ[n] : SSet.{u}) Δ[0] K).hom ≫ P.left
  have w : simplicialJoinBifunctor.map (simplicialJoinInl (∂Δ[n] : SSet.{u}) Δ[0] ×ₘ 𝟙 K) ≫
      left = simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 K) ≫ P.right := by
    dsimp only [left]
    rw [← Category.assoc, HigherToposTheory.mapInl_simplicialJoinAssocIso_hom]
    exact P.w.symm
  let a := sq.desc left P.right w
  have ha : simplicialJoinBifunctor.map (α ×ₘ 𝟙 K) ≫ a = left := sq.inl_desc _ _ _
  have hb : simplicialJoinBifunctor.map (β ×ₘ 𝟙 K) ≫ a = P.right := sq.inr_desc _ _ _
  have tip : boundaryTipMap n K ≫ a = c := by
    have ht' : boundaryTipMap n K =
        simplicialJoinBifunctor.map (simplicialJoinInr (∂Δ[n] : SSet.{u}) Δ[0] ×ₘ 𝟙 K) ≫
          simplicialJoinBifunctor.map (α ×ₘ 𝟙 K) := by
      rw [HigherToposTheory.simplicialJoin_map_comp_map, Category.id_comp, ht]
    rw [ht', Category.assoc, ha]
    dsimp only [left]
    rw [← Category.assoc, HigherToposTheory.mapInr_simplicialJoinAssocIso_hom, hc]
  obtain ⟨l, hl, hlp⟩ := h n a ((joinSuccIso n K).hom ≫ P.base) (by
    apply sq.hom_ext
    · rw [reassoc_of% ha, reassoc_of% hα]
      dsimp only [left]
      rw [Category.assoc, P.w_left]
    · rw [reassoc_of% hb, reassoc_of% hβ, P.w_right]) tip
  refine ⟨(joinSuccIso n K).inv ≫ l, ?_, ?_, ?_⟩
  · apply (cancel_epi (simplicialJoinAssocIso (∂Δ[n] : SSet.{u}) Δ[0] K).hom).mp
    rw [← Category.assoc, ← hα, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hl, ha]
  · rw [← hβ, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hl, hb]
  · rw [Category.assoc, hlp, Iso.inv_hom_id_assoc]

section JoinedBoundary

variable (n : ℕ) (p : X ⟶ S)

local notation "A" => simplicialJoin (∂Δ[n + 1] : SSet) K
local notation "B" => simplicialJoin (Δ[n + 1] : SSet) K
local notation "j" => simplicialJoinBifunctor.map (Subcomplex.ι (boundary (n + 1)) ×ₘ 𝟙 K)

set_option backward.isDefEq.respectTransparency false in
private theorem lift_joined_boundary [InnerFibration p] (a : A ⊗ E ⟶ X) (b : B ⊗ E ⟶ S)
    (h : a ≫ p = j ▷ E ≫ b)
    (hl : ∀ e : E _⦋0⦌, IsRelativeLimitDiagram p
      (boundaryTipMap n K ≫ lift (𝟙 A) (SSet.const e) ≫ a)) :
    ∃ l : B ⊗ E ⟶ X, j ▷ E ≫ l = a ∧ l ≫ p = b := by
  have point {T : SSet.{u}} (t : T _⦋0⦌) :
      j ≫ lift (𝟙 B) (SSet.const t) = lift (𝟙 A) (SSet.const t) ≫ j ▷ T := by
    rw [comp_lift, Category.comp_id, SSet.comp_const, lift_whiskerRight, Category.id_comp]
  refine exists_family_lift j p a b h ?_
  intro m d f hf ha
  cases m with
  | zero =>
    -- At a vertex, use the relative limit of the prescribed last cone.
    let e := SSet.yonedaEquiv d
    have hd : d = SSet.const e := (SSet.yonedaEquiv.symm_apply_apply d).symm.trans
      (SSet.yonedaEquiv_symm_zero e)
    have hv (U : SSet.{u}) : fst U Δ[0] ≫ lift (𝟙 U) (SSet.const e) = U ◁ d := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, whiskerLeft_fst]
      · rw [Category.assoc, lift_snd, whiskerLeft_snd, hd, SSet.comp_const, SSet.comp_const]
    have ha' : (lift (𝟙 A) (SSet.const e) ≫ a) ≫ p = j ≫ lift (𝟙 B) (SSet.const e) ≫ b := by
      rw [Category.assoc, h, ← Category.assoc j, point, Category.assoc]
    obtain ⟨l, hj, hp⟩ : ∃ l : B ⟶ X,
        j ≫ l = lift (𝟙 A) (SSet.const e) ≫ a ∧ l ≫ p = lift (𝟙 B) (SSet.const e) ≫ b :=
      exists_extension_join_of_relativeLimit_at_lastVertex
        (boundary (n + 1)).ι p _ _ ha'
        (fun x ↦ ⟨⟨x, by rw [boundary_obj_eq_univ 0 _ (Nat.succ_pos n)]; trivial⟩, rfl⟩)
        (boundaryLastVertex n) (fun _ ↦ boundary_last_vertex n) (hl e)
    refine ⟨fst _ _ ≫ l, ?_, ?_, ?_⟩
    · rw [Category.assoc, hp, ← Category.assoc, hv]
    · have ht : IsInitial (∂Δ[0] : SSet.{u}) := by
        rw [boundary_zero]
        exact Subcomplex.isInitialBot
      exact (ht.isInitialObj (tensorLeft B)).hom_ext _ _
    · rw [whiskerRight_fst_assoc, hj, ← Category.assoc, hv]
  | succ m =>
    -- In positive dimension the last vertex of the parameter already lies in its boundary.
    have hm := Nat.succ_pos m
    refine fill K (n + 1) (m + 1) hm p (B ◁ d ≫ b) f (A ◁ d ≫ a) hf
      (by rw [Category.assoc, h, whisker_exchange_assoc]) ha ?_
    rw [← boundaryTipMap_comp_ι, Category.assoc, ← Category.assoc j, point,
      Category.assoc, ha, lift_whiskerLeft_assoc, lift_whiskerLeft_assoc,
      SSet.const_comp, SSet.const_comp]
    exact hl _

end JoinedBoundary

open HigherAlgebra.Limits (transpose transpose_bijective comp_transpose transpose_evalAtVertex)

/-- For an inner fibration and an arbitrary simplicial parameter, a cone in the functor
category is a relative limit if evaluating it at each parameter vertex gives a relative limit.
The base diagrams may vary with the parameter. -/
public theorem isRelativeLimitDiagram_ihom_of_pointwise (p : X ⟶ S) [InnerFibration p]
    (c : simplicialLeftCone K ⟶ (ihom E).obj X)
    (h : ∀ e : E _⦋0⦌, IsRelativeLimitDiagram p (c ≫ evalAtVertex e X)) :
    IsRelativeLimitDiagram ((ihom E).map p) c := by
  have post {Y : SSet.{u}} (a : Y ⊗ E ⟶ X) :
      transpose a ≫ (ihom E).map p = transpose (a ≫ p) := by
    rw [transpose, transpose, ← curry_natural_right, Category.assoc]
  apply of_boundary_lifts
  intro n a b h₁ h₂
  obtain ⟨a, rfl⟩ := transpose_bijective.2 a
  obtain ⟨b, rfl⟩ := transpose_bijective.2 b
  rw [post, comp_transpose] at h₁
  obtain ⟨l, hj, hp⟩ := lift_joined_boundary n p a b (transpose_bijective.1 h₁) (by
    intro e
    have hv : boundaryTipMap n K ≫ transpose a ≫ evalAtVertex e X =
        c ≫ evalAtVertex e X := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂)
    rw [transpose_evalAtVertex] at hv
    exact hv.symm ▸ h e)
  exact ⟨transpose l, by rw [comp_transpose, hj], by rw [post, hp]⟩

end

end HigherAlgebra.Quasicategory
