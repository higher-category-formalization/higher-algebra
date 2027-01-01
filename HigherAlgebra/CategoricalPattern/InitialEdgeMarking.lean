module

public import HigherAlgebra.MarkedSimplicialSet.PatternLifting
import HigherAlgebra.CategoricalPattern.OuterHornMarking
import HigherAlgebra.Fibrations.LocallyCocartesianEdges
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimitFinality
import HigherAlgebra.Quasicategory.FinalContraction
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter1.SimplicialJoinEdges
-- Use the implementation of the Book join isomorphism to compare it with the shared coloring.
import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

open CategoryTheory Limits MorphismProperty Opposite SSet HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (IsFinal simplicialJoinColor simplicialJoinColor_eq
  simplicialJoinColor_naturality simplicialJoinInl_color simplicialJoinInr_color)
open scoped Simplicial CategoryTheory.Prod

universe u w

/-!
# Marking the initial edge of a cone

The section of a coCartesian fibration over `Δ[1] ⋆ K` extends across a new vertex
between the two vertices of the interval. The two cones over the final vertex
are limits, so the edge between their apices is an equivalence in the fiber.
This detects the missing coCartesian edge in HA Lemma B.1.12.
-/

namespace HigherAlgebra

open Quasicategory

private noncomputable abbrev joinRight (D : SSet.{u}) {A B : SSet.{u}} (f : A ⟶ B) :
    simplicialJoin A D ⟶ simplicialJoin B D :=
  simplicialJoinBifunctor.map (f ×ₘ 𝟙 D)

private theorem joinRight_comp (D : SSet.{u}) {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    joinRight D f ≫ joinRight D g = joinRight D (f ≫ g) := by
  rw [← Functor.map_comp, prod_comp, Category.comp_id]

@[reassoc]
private theorem inl_joinRight (D : SSet.{u}) {A B : SSet.{u}} (f : A ⟶ B) :
    simplicialJoinInl A D ≫ joinRight D f = f ≫ simplicialJoinInl B D :=
  simplicialJoinInl_naturality f (𝟙 D)

@[reassoc]
private theorem inr_joinRight (D : SSet.{u}) {A B : SSet.{u}} (f : A ⟶ B) :
    simplicialJoinInr A D ≫ joinRight D f = simplicialJoinInr B D := by
  rw [simplicialJoinInr_naturality, Category.id_comp]

private theorem extendAlongCocartesianEdge {D E B : SSet.{u}} {q : E ⟶ B}
    {e : (Δ[1] : SSet.{u}) ⟶ E} (he : IsCocartesianEdge q e)
    (a : simplicialJoin (Δ[0] : SSet.{u}) D ⟶ E) (b : simplicialJoin (Δ[1] : SSet.{u}) D ⟶ B)
    (ha : simplicialJoinInl (Δ[0] : SSet.{u}) D ≫ a = stdSimplex.δ (1 : Fin 2) ≫ e)
    (hb : simplicialJoinInl (Δ[1] : SSet.{u}) D ≫ b = e ≫ q)
    (hab : joinRight D (stdSimplex.δ (1 : Fin 2)) ≫ b = a ≫ q) :
    ∃ l : simplicialJoin (Δ[1] : SSet.{u}) D ⟶ E,
      joinRight D (stdSimplex.δ (1 : Fin 2)) ≫ l = a ∧
      simplicialJoinInl (Δ[1] : SSet.{u}) D ≫ l = e ∧ l ≫ q = b := by
  let I := (Δ[1] : SSet.{u})
  let P := (Δ[0] : SSet.{u})
  let d := simplicialJoinInr P D ≫ a
  have hd : simplicialJoinInr I D ≫ b = d ≫ q := by
    rw [← inr_joinRight D (stdSimplex.δ (1 : Fin 2)), Category.assoc, hab, Category.assoc]
  let x := (simplicialOvercategoryHomEquiv d P).symm ⟨a, rfl⟩
  let y := (simplicialOvercategoryHomEquiv (d ≫ q) I).symm ⟨b, hd⟩
  have hx : (simplicialOvercategoryHomEquiv d P x).val = a := by
    simp only [x, Equiv.apply_symm_apply]
  have hy : (simplicialOvercategoryHomEquiv (d ≫ q) I y).val = b := by
    simp only [y, Equiv.apply_symm_apply]
  obtain ⟨f, hf₀, hfq, hfe⟩ := exists_simplicialOvercategoryPostcomp_of_isCocartesianEdge
    d q x y ((isCocartesianEdge_iff_shared _ _).1 he)
    (by rw [simplicialOvercategoryProjection_homEquiv, hx, ha])
    (by rw [simplicialOvercategoryProjection_homEquiv, hy, hb])
    (by
      apply (simplicialOvercategoryHomEquiv (d ≫ q) P).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_postcomp, simplicialOvercategoryHomEquiv_naturality,
        hx, hy]
      exact hab.symm)
  refine ⟨(simplicialOvercategoryHomEquiv d I f).val, ?_, ?_, ?_⟩
  · rw [← simplicialOvercategoryHomEquiv_naturality, hf₀, hx]
  · rwa [← simplicialOvercategoryProjection_homEquiv]
  · rw [← simplicialOvercategoryHomEquiv_postcomp, hfq, hy]

private theorem apexEdgeOfRelativeLimits {E B K : SSet.{u}} {q : E ⟶ B}
    (hq : IsCocartesianFibration q) (a : simplicialJoin (Δ[1] : SSet.{u}) K ⟶ E)
    (b : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ B)
    (ha : a ≫ q = joinRight K (stdSimplex.σ (0 : Fin 1)) ≫ b)
    (hlim : ∀ i : Fin 2, IsRelativeLimitDiagram q (joinRight K (stdSimplex.δ i) ≫ a)) :
    IsCocartesianEdge q (simplicialJoinInl (Δ[1] : SSet.{u}) K ≫ a) := by
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let I := (Δ[1] : SSet.{u})
  let P := (Δ[0] : SSet.{u})
  let d := simplicialJoinInr I K ≫ a
  have hd : simplicialJoinInr P K ≫ b = d ≫ q := by
    rw [Category.assoc, ha, ← Category.assoc, inr_joinRight]
  let y := (simplicialOvercategoryHomEquiv (d ≫ q) P).symm ⟨b, hd⟩
  let x := (simplicialOvercategoryHomEquiv d I).symm ⟨a, rfl⟩
  have hx : (simplicialOvercategoryHomEquiv d I x).val = a := by simp only [x, Equiv.apply_symm_apply]
  have hy : (simplicialOvercategoryHomEquiv (d ≫ q) P y).val = b := by simp only [y, Equiv.apply_symm_apply]
  let F := simplicialOvercategoryPostcomp d q
  have hxy : x ≫ F = stdSimplex.σ (0 : Fin 1) ≫ y := by
    apply (simplicialOvercategoryHomEquiv (d ≫ q) I).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_postcomp, hx, simplicialOvercategoryHomEquiv_naturality, hy]
    exact ha
  let l := pullback.lift x (stdSimplex.σ (0 : Fin 1)) hxy
  have hl₁ : l ≫ pullback.fst F y = x := pullback.lift_fst _ _ _
  let : InnerFibration (pullback.snd F y) := inferInstance
  let : P.Quasicategory := quasicategory_stdSimplex 0
  let : (pullback F y).Quasicategory := quasicategory_of_innerFibration (pullback.snd F y)
  have hf (i : Fin 2) :
      IsFinal (pullback F y) (SSet.yonedaEquiv (stdSimplex.δ i ≫ l)) := by
    apply isFinal_overcategoryPullback_of_relativeLimit q d y
    · intro n c _
      exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hl₁,
        simplicialOvercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply,
        simplicialOvercategoryHomEquiv_naturality, hx]
      exact hlim i
  have hEq : IsEquivalenceEdge l := by
    apply isEquivalenceEdge_of_isFinal
    · simpa only [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
        using hf 1
    · simpa only [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
        using hf 0
  let v := y ≫ simplicialOvercategoryProjection (d ≫ q)
  have w : (pullback.fst F y ≫ simplicialOvercategoryProjection d) ≫ q =
      pullback.snd F y ≫ v := by
    calc
      _ = pullback.fst F y ≫
          (simplicialOvercategoryProjection d ≫ q) := Category.assoc _ _ _
      _ = pullback.fst F y ≫
          (F ≫ simplicialOvercategoryProjection (d ≫ q)) :=
        congrArg (_ ≫ ·) (simplicialOvercategoryPostcomp_projection d q).symm
      _ = (pullback.fst F y ≫ F) ≫ simplicialOvercategoryProjection (d ≫ q) :=
        (Category.assoc _ _ _).symm
      _ = (pullback.snd F y ≫ y) ≫ simplicialOvercategoryProjection (d ≫ q) :=
        congrArg (· ≫ _) pullback.condition
      _ = _ := Category.assoc _ _ _
  let m := pullback.lift _ _ w
  have hm : l ≫ m ≫ pullback.fst q v = simplicialJoinInl I K ≫ a := by
    rw [pullback.lift_fst, ← Category.assoc, hl₁,
      simplicialOvercategoryProjection_homEquiv, hx]
  have : InnerFibration (pullback.snd q v) := inferInstance
  have hinv := (isIso_homMk_iff_nonempty_invStruct _).1
    ((EdgeClass.isEquivalenceEdge_edge_iff (Edge.mk' (SSet.yonedaEquiv l))).1
      (by simpa using hEq))
  have hco : IsCocartesianEdge (pullback.snd q v) (l ≫ m) :=
    (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct _ _
        ⟨(hinv.some.map m).ofEq (SSet.yonedaEquiv_comp _ _).symm⟩)
  apply isCocartesianEdge_of_isLocallyCocartesianEdge hq
  rw [← hm, ← Category.assoc]
  exact (isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback q v) _).1
    hco.isLocallyCocartesianEdge

private noncomputable def splitJoin (n : ℕ) (K : SSet.{u}) :
    simplicialJoin (Δ[n + 1] : SSet.{u}) K ≅
      simplicialJoin (Δ[n] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) K) :=
  (simplicialJoinFixedRight K).mapIso (simplicialJoinStdIso n 0).symm ≪≫
    simplicialJoinAssocIso (Δ[n] : SSet.{u}) Δ[0] K

private theorem splitJoin_face (K : SSet.{u}) :
    joinRight K (stdSimplex.δ (1 : Fin 3)) ≫ (splitJoin 1 K).hom =
      (splitJoin 0 K).hom ≫
        joinRight (simplicialJoin (Δ[0] : SSet.{u}) K) (stdSimplex.δ (1 : Fin 2)) := by
  have h := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
  have hδ : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌) =
      SimplexCategory.δ (1 : Fin 3) := by decide
  rw [hδ] at h
  have h' : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫ joinRight (Δ[0] : SSet.{u}) (stdSimplex.δ (1 : Fin 2)) := by
    apply (Iso.eq_inv_comp _).2
    have h' : joinRight (Δ[0] : SSet.{u}) (stdSimplex.δ (1 : Fin 2)) ≫ (simplicialJoinStdIso 1 0).hom =
        (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) := by
      have hm : SSet.stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u}) :=
        SSet.stdSimplex.map_id _
      rw [hm] at h
      exact h
    rw [← Category.assoc, ← h', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change joinRight K (stdSimplex.δ (1 : Fin 3)) ≫
      joinRight K (simplicialJoinStdIso 1 0).inv ≫ _ =
    (joinRight K (simplicialJoinStdIso 0 0).inv ≫ _) ≫ _
  rw [← Category.assoc, joinRight_comp, h', ← joinRight_comp, Category.assoc, Category.assoc]
  have hn := simplicialJoinAssocIso_naturality
    (stdSimplex.δ (1 : Fin 2)) (𝟙 (Δ[0] : SSet.{u})) (𝟙 K)
  rw [simplicialJoin_map_id] at hn
  exact congrArg (joinRight K (simplicialJoinStdIso 0 0).inv ≫ ·) hn

private theorem inl_splitJoin_inv (n : ℕ) (K : SSet.{u}) :
    simplicialJoinInl (Δ[n] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) K) ≫
      (splitJoin n K).inv =
    SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ≫
      simplicialJoinInl (Δ[n + 1] : SSet.{u}) K := by
  change simplicialJoinInl _ _ ≫ (simplicialJoinAssocIso (Δ[n] : SSet.{u}) Δ[0] K).inv ≫
    joinRight K (simplicialJoinStdIso n 0).hom = _
  rw [← Category.assoc, inl_simplicialJoinAssocIso_inv, Category.assoc, inl_joinRight,
    ← Category.assoc, simplicialJoinStdIso_inl]

private theorem inl_splitJoin_one (K : SSet.{u}) :
    simplicialJoinInl (Δ[1] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) K) ≫
      (splitJoin 1 K).inv =
      stdSimplex.δ (2 : Fin 3) ≫ simplicialJoinInl (Δ[2] : SSet.{u}) K := by
  rw [inl_splitJoin_inv]
  congr 2
  decide

private theorem inl_splitJoin_zero (K : SSet.{u}) :
    simplicialJoinInl (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) K) ≫
      (splitJoin 0 K).inv =
      stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u}) K := by
  rw [inl_splitJoin_inv]
  congr 2
  decide

private theorem splitFinalVertex (K : SSet.{u}) :
    lastVertexCone 1 K = joinRight K (stdSimplex.δ (0 : Fin 2)) := by
  change joinRight K (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (Fin.last 1))) = _
  rw [SSet.yonedaEquiv_symm_zero, stdSimplex.δ_zero_eq_const]
  rfl

private noncomputable abbrev joinLeg {A K : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ A)
    (k : (Δ[0] : SSet.{u}) ⟶ K) : (Δ[1] : SSet.{u}) ⟶ simplicialJoin A K :=
  (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (x ×ₘ k)

@[reassoc]
private theorem joinLeg_joinRight {A B K : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ A)
    (k : (Δ[0] : SSet.{u}) ⟶ K) (f : A ⟶ B) :
    joinLeg x k ≫ joinRight K f = joinLeg (x ≫ f) k := by
  simp only [joinLeg, joinRight, Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id]

private noncomputable abbrev joinColor (A K : SSet.{u}) :
    simplicialJoin A K ⟶ Δ[1] := simplicialJoinColor A K

private theorem joinLeg_color {A K : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ A)
    (k : (Δ[0] : SSet.{u}) ⟶ K) :
    joinLeg x k ≫ joinColor A K = 𝟙 _ := by
  have h : simplicialJoinBifunctor.map (x ×ₘ k) ≫ joinColor A K =
      joinColor (Δ[0] : SSet.{u}) Δ[0] := simplicialJoinColor_naturality x k
  have hv : joinColor (Δ[0] : SSet.{u}) Δ[0] = (simplicialJoinStdIso 0 0).hom := by
    have w := simplicialJoinColor_eq (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})
    have hid : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ :=
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _
    rw [show stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _, hid, Category.id_comp] at w
    exact w
  rw [joinLeg, Category.assoc, h, hv, Iso.inv_hom_id]

private theorem joinLeg_ne_initial {K : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (k : (Δ[0] : SSet.{u}) ⟶ K) :
    joinLeg x k ≠ simplicialJoinInl (Δ[1] : SSet.{u}) K := by
  intro h
  have w := joinLeg_color x k
  have h₀ : simplicialJoinInl (Δ[1] : SSet.{u}) K ≫ joinColor (Δ[1] : SSet.{u}) K =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := simplicialJoinInl_color _ _
  rw [h, h₀, stdSimplex.δ_one_eq_const, SSet.comp_const] at w
  simpa only [Category.comp_id, stdSimplex.δ_zero_eq_const, SSet.comp_const,
    SSet.yonedaEquiv_const, Equiv.apply_symm_apply, Fin.zero_ne_one] using
    congrArg (fun e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦
      SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e))) w

private theorem inr_ne_initial {K : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ K) :
    e ≫ simplicialJoinInr (Δ[1] : SSet.{u}) K ≠ simplicialJoinInl (Δ[1] : SSet.{u}) K := by
  intro h
  have w := congrArg (· ≫ joinColor (Δ[1] : SSet.{u}) K) h
  have h₀ : simplicialJoinInl (Δ[1] : SSet.{u}) K ≫ joinColor (Δ[1] : SSet.{u}) K =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := simplicialJoinInl_color _ _
  have h₁ : simplicialJoinInr (Δ[1] : SSet.{u}) K ≫ joinColor (Δ[1] : SSet.{u}) K =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := simplicialJoinInr_color _ _
  rw [Category.assoc, h₀, h₁, stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const,
    SSet.comp_const, SSet.comp_const, SSet.comp_const] at w
  apply (by decide : (1 : Fin 2) ≠ 0)
  simpa only [stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] using
    congrArg (fun e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦
      SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e))) w

private theorem cocartesianEdgesOfCone {E B K : SSet.{u}} {q : E ⟶ B}
    (hq : IsCocartesianFibration q) (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ E)
    (hk : ∀ k : (Δ[1] : SSet.{u}) ⟶ K,
      IsCocartesianEdge q (k ≫ simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c))
    (hl : ∀ v : (Δ[0] : SSet.{u}) ⟶ K, IsCocartesianEdge q (joinLeg (𝟙 _) v ≫ c)) :
    ∀ k, IsCocartesianEdge q (k ≫ c) := by
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  intro k
  rcases simplicialJoin_edge_mem_range_cases (SSet.yonedaEquiv k) with ⟨e, h⟩ | ⟨e, h⟩ |
    ⟨x, v, e, h⟩
  · have eq : k = SSet.yonedaEquiv.symm e ≫ simplicialJoinInl (Δ[0] : SSet.{u}) K :=
      SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, h])
    rw [eq, Category.assoc,
      show SSet.yonedaEquiv.symm e = stdSimplex.σ (0 : Fin 1) from stdSimplex.isTerminalObj₀.hom_ext _ _,
      ← Equiv.symm_apply_apply SSet.yonedaEquiv
        (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ c), SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    exact isCocartesianEdge_of_isLocallyCocartesianEdge hq (isLocallyCocartesianEdge_const _ _)
  · have eq : k = SSet.yonedaEquiv.symm e ≫ simplicialJoinInr (Δ[0] : SSet.{u}) K :=
      SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, h])
    rw [eq, Category.assoc]
    exact hk _
  · have eq : k = SSet.yonedaEquiv.symm e ≫
        simplicialJoinBifunctor.map ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ×ₘ
          (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K)) :=
      SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, h])
    rw [eq, show (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _]
    let f := SSet.yonedaEquiv.symm e ≫ (simplicialJoinStdIso 0 0).hom
    have hf : SSet.yonedaEquiv.symm e = f ≫ (simplicialJoinStdIso 0 0).inv := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hf, Category.assoc, Category.assoc]
    rcases stdSimplex_one_edge_cases f with hdeg | hid
    · let t := stdSimplex.δ (0 : Fin 2) ≫ f
      have ht : f = SSet.const (SSet.yonedaEquiv t) := by
        calc
          f = stdSimplex.σ (0 : Fin 1) ≫ t := stdSimplex_edge_eq_of_apply_eq f hdeg
          _ = _ := by
            have ht' : t = SSet.const (SSet.yonedaEquiv t) :=
              (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero _)
            rw [congrArg (stdSimplex.σ (0 : Fin 1) ≫ ·) ht', SSet.comp_const]
      rw [ht, SSet.const_comp]
      exact isCocartesianEdge_of_isLocallyCocartesianEdge hq (isLocallyCocartesianEdge_const _ _)
    · rw [hid, Category.id_comp]
      exact hl (SSet.const v)


private noncomputable abbrev legTriangle {K : SSet.{u}} (k : (Δ[0] : SSet.{u}) ⟶ K) :
    (Δ[2] : SSet.{u}) ⟶ simplicialJoin (Δ[1] : SSet.{u}) K :=
  (simplicialJoinStdIso 1 0).inv ≫ simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ k)

private theorem legTriangle_first {K : SSet.{u}} (k : (Δ[0] : SSet.{u}) ⟶ K) :
    stdSimplex.δ (2 : Fin 3) ≫ legTriangle k = simplicialJoinInl (Δ[1] : SSet.{u}) K := by
  have h : SimplexCategory.δ (2 : Fin 3) = AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ :=
    by decide
  change SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ _ = _
  rw [h, ← simplicialJoinStdIso_inl, legTriangle, Category.assoc, Iso.hom_inv_id_assoc,
    simplicialJoinInl_naturality, Category.id_comp]

private theorem legTriangle_leg {K : SSet.{u}} (k : (Δ[0] : SSet.{u}) ⟶ K) (i : Fin 2) :
    stdSimplex.δ i.castSucc ≫ legTriangle k = joinLeg (stdSimplex.δ i) k := by
  have h := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  have hδ : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ i.castSucc := by fin_cases i <;> decide
  rw [hδ] at h
  have hv : stdSimplex.δ i.castSucc ≫ (simplicialJoinStdIso 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫ joinRight (Δ[0] : SSet.{u}) (stdSimplex.δ i) := by
    apply (Iso.eq_inv_comp _).2
    have h' : joinRight (Δ[0] : SSet.{u}) (stdSimplex.δ i) ≫ (simplicialJoinStdIso 1 0).hom =
        (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.castSucc := by
      have hm : SSet.stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u}) :=
        SSet.stdSimplex.map_id _
      rw [hm] at h
      exact h
    rw [← Category.assoc, ← h', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [legTriangle, ← Category.assoc, hv, Category.assoc, ← Functor.map_comp, prod_comp,
    Category.comp_id, Category.id_comp]


private theorem collapse_first_face :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  change SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 _
  rw [← Functor.map_comp, show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
    𝟙 ⦋1⦌ by decide]
  exact SSet.stdSimplex.map_id _

private theorem collapse_long_face :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 _
  rw [← Functor.map_comp, show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
    𝟙 ⦋1⦌ by decide]
  exact SSet.stdSimplex.map_id _

private theorem collapse_last_face :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
  change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
    SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
      SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  decide

private theorem vertex_face (i : Fin 2) (j : Fin 3) (i' : Fin 2) (j' : Fin 3)
    (h : SimplexCategory.δ i ≫ SimplexCategory.δ j = SimplexCategory.δ i' ≫ SimplexCategory.δ j') :
    stdSimplex.δ i ≫ stdSimplex.δ j = stdSimplex.δ i' ≫ stdSimplex.δ j' := by
  change SSet.stdSimplex.map (SimplexCategory.δ i) ≫
      SSet.stdSimplex.map (SimplexCategory.δ j) =
    SSet.stdSimplex.map (SimplexCategory.δ i') ≫ SSet.stdSimplex.map (SimplexCategory.δ j')
  rw [← Functor.map_comp, ← Functor.map_comp, h]

/-- The section step of HA B.1.12. If the edges of a section over `Δ[1] ⋆ K` other than
the initial edge are coCartesian, then the initial edge is coCartesian too, provided
the coCartesian sections over the final vertex cone are relative limits. -/
public theorem isCocartesianEdge_initial_of_section {E K : SSet.{u}}
    {q : E ⟶ simplicialJoin (Δ[1] : SSet.{u}) K} (hq : IsCocartesianFibration q)
    {s : simplicialJoin (Δ[1] : SSet.{u}) K ⟶ E} (hs : s ≫ q = 𝟙 _)
    (h : ∀ k : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[1] : SSet.{u}) K,
      k ≠ simplicialJoinInl (Δ[1] : SSet.{u}) K → IsCocartesianEdge q (k ≫ s))
    (hlim : ∀ c : simplicialLeftCone K ⟶ E, c ≫ q = lastVertexCone 1 K →
      (∀ k, IsCocartesianEdge q (k ≫ c)) → IsRelativeLimitDiagram q c) :
    IsCocartesianEdge q (simplicialJoinInl (Δ[1] : SSet.{u}) K ≫ s) := by
  let I := (Δ[1] : SSet.{u})
  let P := (Δ[0] : SSet.{u})
  let D := simplicialJoin P K
  let i := simplicialJoinInl I K
  let c := joinRight K (stdSimplex.σ (1 : Fin 2))
  let f := joinRight K (stdSimplex.δ (1 : Fin 3))
  let e₂ := stdSimplex.δ (2 : Fin 3)
  let e₁ := stdSimplex.δ (1 : Fin 3)
  let e₀ := stdSimplex.δ (0 : Fin 3)
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have hf : f ≫ c = 𝟙 _ := by
    rw [joinRight_comp, collapse_long_face]
    exact simplicialJoin_map_id _ _
  obtain ⟨e, he₀, heq, he⟩ := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).2
    i (stdSimplex.δ (1 : Fin 2) ≫ i ≫ s) (by
      rw [Category.assoc, Category.assoc, hs]
      exact congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) (Category.comp_id i))
  -- Insert the chosen lift of the initial edge, repeating the final vertex in the base.
  have hface : joinRight D (stdSimplex.δ (1 : Fin 2)) ≫ (splitJoin 1 K).inv =
      (splitJoin 0 K).inv ≫ f := by
    apply (Iso.comp_inv_eq _).2
    rw [Category.assoc]
    exact (Iso.eq_inv_comp _).2 (splitJoin_face K).symm
  obtain ⟨t, ht₀, ht₁, htq⟩ := extendAlongCocartesianEdge he
    ((splitJoin 0 K).inv ≫ s) ((splitJoin 1 K).inv ≫ c)
    (by rw [← Category.assoc, inl_splitJoin_zero]; simpa only [Category.assoc] using he₀.symm)
    (by rw [← Category.assoc, inl_splitJoin_one, Category.assoc, inl_joinRight,
      ← Category.assoc, collapse_first_face, Category.id_comp, heq])
    (by rw [← Category.assoc, hface, Category.assoc, hf, Category.assoc, hs])
  let a := (splitJoin 1 K).hom ≫ t
  have haq : a ≫ q = c := by rw [Category.assoc, htq, Iso.hom_inv_id_assoc]
  have ha₀ : f ≫ a = s := by
    rw [← Category.assoc, splitJoin_face, Category.assoc, ht₀, Iso.hom_inv_id_assoc]
  have ha₁ : e₂ ≫ simplicialJoinInl _ K ≫ a = e := by
    rw [← Category.assoc, ← inl_splitJoin_one, Category.assoc, Iso.inv_hom_id_assoc]
    exact ht₁
  have htriangle (τ : (Δ[2] : SSet.{u}) ⟶ E) (hfirst : IsCocartesianEdge q (e₂ ≫ τ)) :
      IsCocartesianEdge q (e₀ ≫ τ) ↔ IsCocartesianEdge q (e₁ ≫ τ) := by
    have hlocal := isLocallyCocartesianEdge_last_iff_long q τ hfirst
    exact ⟨fun hlast ↦ isCocartesianEdge_of_isLocallyCocartesianEdge hq
        (hlocal.1 hlast.isLocallyCocartesianEdge),
      fun hlong ↦ isCocartesianEdge_of_isLocallyCocartesianEdge hq
        (hlocal.2 hlong.isLocallyCocartesianEdge)⟩
  have hright (k : I ⟶ K) :
      IsCocartesianEdge q (k ≫ simplicialJoinInr (Δ[2] : SSet.{u}) K ≫ a) := by
    rw [← inr_joinRight_assoc K e₁, ha₀]
    exact (Category.assoc k (simplicialJoinInr I K) s) ▸ h _ (inr_ne_initial k)
  have hleft_leg (k : P ⟶ K) : IsCocartesianEdge q
      (joinLeg (stdSimplex.δ (1 : Fin 2)) k ≫ joinRight K e₀ ≫ a) := by
    let τ := legTriangle k ≫ joinRight K e₂ ≫ a
    have hfirst : IsCocartesianEdge q (e₂ ≫ τ) := by
      change IsCocartesianEdge q (stdSimplex.δ (2 : Fin 3) ≫ (legTriangle k ≫ joinRight K e₂ ≫ a))
      rw [← Category.assoc, legTriangle_first, ← Category.assoc, inl_joinRight, Category.assoc, ha₁]
      exact he
    have hx : stdSimplex.δ (1 : Fin 2) ≫ e₂ = stdSimplex.δ (1 : Fin 2) ≫ e₁ :=
      vertex_face 1 2 1 1 (by decide)
    have hy : stdSimplex.δ (0 : Fin 2) ≫ e₂ = stdSimplex.δ (1 : Fin 2) ≫ e₀ :=
      vertex_face 0 2 1 0 (by decide)
    have hlast : e₀ ≫ τ = joinLeg (stdSimplex.δ (1 : Fin 2)) k ≫ joinRight K e₀ ≫ a := by
      change stdSimplex.δ (Fin.castSucc (0 : Fin 2)) ≫
        (legTriangle k ≫ joinRight K e₂ ≫ a) = _
      rw [← Category.assoc, legTriangle_leg, ← Category.assoc, joinLeg_joinRight, hy,
        ← joinLeg_joinRight, Category.assoc]
    have hlong : e₁ ≫ τ = joinLeg (stdSimplex.δ (1 : Fin 2)) k ≫ s := by
      change stdSimplex.δ (Fin.castSucc (1 : Fin 2)) ≫
        (legTriangle k ≫ joinRight K e₂ ≫ a) = _
      rw [← Category.assoc, legTriangle_leg, ← Category.assoc, joinLeg_joinRight, hx,
        ← joinLeg_joinRight, Category.assoc, ha₀]
    rw [← hlast]
    apply (htriangle τ hfirst).2
    rw [hlong]
    exact h _ (joinLeg_ne_initial _ k)
  have hvertical : (joinRight K e₀ ≫ a) ≫ q =
      joinRight K (stdSimplex.σ (0 : Fin 1)) ≫ joinRight K (stdSimplex.δ (0 : Fin 2)) := by
    rw [Category.assoc, haq, joinRight_comp, collapse_last_face, ← joinRight_comp]
  have hrel (j : Fin 2) : IsRelativeLimitDiagram q
      (joinRight K (stdSimplex.δ j) ≫ joinRight K e₀ ≫ a) := by
    apply hlim
    · change (joinRight K (stdSimplex.δ j) ≫ (joinRight K e₀ ≫ a)) ≫ q =
        lastVertexCone 1 K
      rw [Category.assoc, hvertical, splitFinalVertex, ← Category.assoc, joinRight_comp]
      have hd : stdSimplex.δ j ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{u}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hd, show joinRight K (𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ from simplicialJoin_map_id _ _,
        Category.id_comp]
    · refine cocartesianEdgesOfCone hq (joinRight K (stdSimplex.δ j) ≫ joinRight K e₀ ≫ a) ?_ ?_
      · intro k
        rw [inr_joinRight_assoc, inr_joinRight_assoc]
        exact hright k
      · intro k
        rw [← Category.assoc, joinLeg_joinRight, Category.id_comp]
        fin_cases j
        · change IsCocartesianEdge q
            (joinLeg (stdSimplex.δ (0 : Fin 2)) k ≫ joinRight K e₀ ≫ a)
          have hz : stdSimplex.δ (0 : Fin 2) ≫ e₀ =
              stdSimplex.δ (0 : Fin 2) ≫ e₁ := vertex_face 0 0 0 1 (by decide)
          rw [← Category.assoc, joinLeg_joinRight, hz, ← joinLeg_joinRight,
            Category.assoc, ha₀]
          exact h _ (joinLeg_ne_initial _ k)
        · exact hleft_leg k
  let τ := simplicialJoinInl (Δ[2] : SSet.{u}) K ≫ a
  have hfirst : IsCocartesianEdge q (e₂ ≫ τ) := ha₁ ▸ he
  have hlast : IsCocartesianEdge q (e₀ ≫ τ) := by
    rw [← Category.assoc, ← inl_joinRight, Category.assoc]
    exact apexEdgeOfRelativeLimits hq (joinRight K e₀ ≫ a)
      (joinRight K (stdSimplex.δ (0 : Fin 2))) hvertical hrel
  have hlong := (htriangle τ hfirst).1 hlast
  rwa [← Category.assoc, ← inl_joinRight, Category.assoc, ha₀] at hlong

open HigherToposTheory.MarkedSSet

/-- The identity on the join of an interval with `K`, adding the initial edge to the marking. -/
public noncomputable abbrev markInitialJoinEdge (K : SSet.{u}) :
    ofEdges (simplicialJoin (Δ[1] : SSet.{u}) K)
      {e | e ≠ simplicialJoinInl (Δ[1] : SSet.{u}) K} ⟶
      sharp.obj (simplicialJoin (Δ[1] : SSet.{u}) K) :=
  ofEdgesLift _ _ (𝟙 _) (fun _ _ ↦ trivial)

namespace MarkedOver

/-- HA B.1.12. Adding the initial edge is pattern-anodyne when the map from the join
respects the pattern and restricts to the specified diagram on the final vertex cone. -/
public theorem patternAnodyne_markInitialJoinEdge
    {S : SSet.{u}} {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)}
    {T : Set ((Δ[2] : SSet.{u}) ⟶ S)}
    {A : Type w} {K : A → SSet.{u}} {p : ∀ α, simplicialLeftCone (K α) ⟶ S}
    (hp : IsCategoricalPattern S MS T K p) (α : A)
    (b : simplicialJoin (Δ[1] : SSet.{u}) (K α) ⟶ S)
    (hb : ∀ e, e ≫ b ∈ MS) (ht : ∀ σ, σ ≫ b ∈ T)
    (hcone : lastVertexCone 1 (K α) ≫ b = p α) :
    patternAnodyne MS T p (cell (markInitialJoinEdge (K α)) b (fun e _ ↦ hb e)) := by
  apply patternAnodyne_cell_of_extension hp (fun _ : PUnit.{u + 1} ↦ α)
  intro X Y F hm hlimits b' hb' he a ha hw
  let f := F.hom.left.hom
  let j := lastVertexCone 1 (K α)
  let q := pullback.snd f b'
  let g := pullback.fst f b'
  have hmark (e) : e ≫ b' ∈ Y.obj.left.marked := hb' e trivial
  have htri (σ) : (σ ≫ b') ≫ Y.obj.hom.hom ∈ T := by
    rw [Category.assoc, he]
    exact ht σ
  change a ≫ f = 𝟙 _ ≫ b' at hw
  rw [Category.id_comp] at hw
  have hq : IsCocartesianFibration q := hm.isCocartesianFibration_pullback_snd b' hmark htri
  have : InnerFibration f := hm.1
  have hMarked : X.obj.left.marked = {e | e ≫ f ∈ Y.obj.left.marked ∧
      IsLocallyCocartesianEdge f e} := hm.marked_eq
  let s := pullback.lift a (𝟙 _) (by simpa only [Category.id_comp] using hw)
  have hs : s ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have hsg : s ≫ g = a := pullback.lift_fst _ _ _
  have pb := IsPullback.of_hasPullback f b'
  have hco (e) (hne : e ≠ simplicialJoinInl (Δ[1] : SSet.{u}) (K α)) :
      IsCocartesianEdge q (e ≫ s) := by
    have hm' := ha e (Or.inl hne)
    rw [hMarked] at hm'
    refine isCocartesianEdge_of_isLocallyCocartesianEdge hq
      ((isLocallyCocartesianEdge_iff_of_isPullback pb (e ≫ s)).2 ?_)
    rw [Category.assoc, hsg]
    exact hm'.2
  have hlim (r : simplicialLeftCone (K α) ⟶ pullback f b') (hr : r ≫ q = j)
      (hc : ∀ e, IsCocartesianEdge q (e ≫ r)) : IsRelativeLimitDiagram q r := by
    apply isRelativeLimitDiagram_of_isPullback pb
    have hcone' : (j ≫ b') ≫ Y.obj.hom.hom = p α := by
      rw [Category.assoc, he]
      exact hcone
    have hmark' (e) : e ≫ (j ≫ b') ∈ Y.obj.left.marked := by
      rw [← Category.assoc]
      exact hmark _
    have htri' (σ) : (σ ≫ (j ≫ b')) ≫ Y.obj.hom.hom ∈ T := by
      rw [← Category.assoc σ j b']
      exact htri _
    have hq' := hm.isCocartesianFibration_pullback_snd (j ≫ b') hmark' htri'
    apply hlimits PUnit.unit (j ≫ b') hmark' hcone'
    · rw [Category.assoc, pullback.condition, ← Category.assoc, hr]
    · intro e
      apply IsCocartesianEdgeOver.of_isLocallyCocartesianEdge hq'
      · change (e ≫ r ≫ g) ≫ f = e ≫ j ≫ b'
        rw [Category.assoc, Category.assoc, show g ≫ f = q ≫ b' from pullback.condition,
          ← Category.assoc r, hr]
      · rw [← Category.assoc]
        exact (isLocallyCocartesianEdge_iff_of_isPullback pb (e ≫ r)).1 (hc e).isLocallyCocartesianEdge
  have hinit := isCocartesianEdge_initial_of_section hq hs hco hlim
  refine ⟨a, Category.id_comp _, hw, fun e _ ↦ ?_⟩
  have hall : IsCocartesianEdge q (e ≫ s) := by
    by_cases h : e = simplicialJoinInl (Δ[1] : SSet.{u}) (K α)
    · simpa only [h] using hinit
    · exact hco e h
  have hlc := (isLocallyCocartesianEdge_iff_of_isPullback pb (e ≫ s)).1 hall.isLocallyCocartesianEdge
  rw [Category.assoc, hsg] at hlc
  rw [hMarked]
  exact ⟨by rw [Category.assoc, hw]; exact hmark e, hlc⟩

end MarkedOver

end HigherAlgebra
