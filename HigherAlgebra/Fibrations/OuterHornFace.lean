module

public import HigherAlgebra.Fibrations.CocartesianEdgesOver
import HigherAlgebra.Quasicategory.RelativelyFinal
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter2.FibrationClasses
import Mathlib.CategoryTheory.LiftingProperties.Limits
-- Use the description of the first outer horn as a pushout of joins.
import all LeanFormalizations.Quasicategories.FirstOuterHornFilling

/-!
# Lifts of an outer horn over a coCartesian edge of a face

Let `p : X ⟶ S` be an inner fibration and let `c` be a simplex of `S` of dimension `n + 2`. We lift
the horn `Λ[n + 2, 0]` over `c` when its first edge is coCartesian in the base change along one
2-simplex of `c`, the face with the vertices `0`, `1` and `n + 2`. The edge need not be coCartesian
for `p`.

## Main result

* `exists_lift_horn_of_isCocartesianEdgeOver`: the lift of the horn.

The horn is a pushout of joins with a simplex `Δ[n]`. The contraction of `Δ[n]` to its last vertex
deforms `c` into a simplex that factors through the face.
-/

public section

open CategoryTheory Limits Opposite SSet CartesianMonoidalCategory MonoidalCategory
open HigherToposTheory
open LeanFormalizations.Quasicategories (boundaryLastVertex joinLeftCofaceOrdinalIso
  joinLeftCofaceOrdinalIso_val
  firstOuterJoinIso firstOuterEndpointToHorn joinedBoundaryToFirstOuterHorn firstOuterHornToJoin
  firstOuterEndpoint_isPushout firstOuterEndpointToHorn_comp_firstOuterHornToJoin
  joinedBoundaryToFirstOuterHorn_ι)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Quasicategory

variable {X S B : SSet.{u}} {p : X ⟶ S}

/-- The first outer horn is the pushout of `Δ[1] ⋆ ∂Δ[n]` and `Δ[0] ⋆ Δ[n]`. The join of `Δ[1]`
with the last vertex of `Δ[n]` is the triangle on the first two vertices and the last vertex. -/
private theorem exists_firstOuterHorn_pushout (n : ℕ) :
    ∃ (α : simplicialJoin (Δ[1] : SSet.{u}) (∂Δ[n] : SSet.{u}) ⟶ (Λ[0 + n + 2, 0] : SSet.{u}))
      (β : simplicialJoin (Δ[0] : SSet.{u}) Δ[n] ⟶ (Λ[0 + n + 2, 0] : SSet.{u}))
      (e : simplicialJoin (Δ[1] : SSet.{u}) Δ[n] ≅ Δ[0 + n + 2]),
      IsPushout (simplicialJoinBifunctor.map ((stdSimplex.δ (1 : Fin 2)) ×ₘ 𝟙 (∂Δ[n] : SSet.{u})))
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (boundary.{u} n).ι)) α β ∧
      α ≫ (horn (0 + n + 2) 0).ι =
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ (boundary n).ι) ≫ e.hom ∧
      β ≫ (horn (0 + n + 2) 0).ι = simplicialJoinBifunctor.map
        ((stdSimplex.δ (1 : Fin 2)) ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫ e.hom ∧
      simplicialJoinInl _ _ ≫ α = LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ∧
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ
        (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[0] : SSet.{u}) ⟶ Δ[n])) ≫
          e.hom = (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom ≫
            SSet.yonedaEquiv.symm
              (stdSimplex.triangle 0 1 (Fin.last (0 + n + 2)) (by simp) (Fin.le_last _)) := by
  refine ⟨joinedBoundaryToFirstOuterHorn n, firstOuterEndpointToHorn n, firstOuterJoinIso n,
    firstOuterEndpoint_isPushout n, joinedBoundaryToFirstOuterHorn_ι n, ?_, rfl, ?_⟩
  · have h := congrArg (· ≫ (firstOuterJoinIso n).hom)
      (firstOuterEndpointToHorn_comp_firstOuterHornToJoin.{u} n)
    dsimp only [firstOuterHornToJoin] at h
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    exact h
  · have hc : (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) =
        stdSimplex.map (⦋0⦌.const ⦋n⦌ (Fin.last n)) := rfl
    have hm := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u} (𝟙 ⦋1⦌)
      (⦋0⦌.const ⦋n⦌ (Fin.last n))
    rw [CategoryTheory.Functor.map_id] at hm
    rw [hc]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ stdSimplex.map
      (joinLeftCofaceOrdinalIso 0 n).hom) hm).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ?_)))
    rw [← CategoryTheory.Functor.map_comp]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_map, Equiv.apply_symm_apply]
    apply stdSimplex.ext
    intro k
    apply Fin.ext
    refine (joinLeftCofaceOrdinalIso_val 0 n _).trans ?_
    have hl (i : Fin 2) := congrArg (fun f ↦ (f.toOrderHom i).val)
      (AugmentedSimplexCategory.inl_comp_tensorHom (x₁ := .of ⦋1⦌) (y₁ := .of ⦋1⦌)
        (x₂ := .of ⦋0⦌) (y₂ := .of ⦋n⦌) (𝟙 ⦋1⦌) (⦋0⦌.const ⦋n⦌ (Fin.last n)))
    have hr (i : Fin 1) := congrArg (fun f ↦ (f.toOrderHom i).val)
      (AugmentedSimplexCategory.inr_comp_tensorHom (x₁ := .of ⦋1⦌) (y₁ := .of ⦋1⦌)
        (x₂ := .of ⦋0⦌) (y₂ := .of ⦋n⦌) (𝟙 ⦋1⦌) (⦋0⦌.const ⦋n⦌ (Fin.last n)))
    let t := (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋1⦌) (⦋0⦌.const ⦋n⦌ (Fin.last n))).toOrderHom
    fin_cases k
    · exact (congrArg (fun x ↦ (t x).val) (AugmentedSimplexCategory.inl'_eval ⦋1⦌ ⦋0⦌ 0)).symm.trans
        ((hl 0).trans (congrArg Fin.val (AugmentedSimplexCategory.inl'_eval ⦋1⦌ ⦋n⦌ 0)))
    · exact (congrArg (fun x ↦ (t x).val) (AugmentedSimplexCategory.inl'_eval ⦋1⦌ ⦋0⦌ 1)).symm.trans
        ((hl 1).trans (congrArg Fin.val (AugmentedSimplexCategory.inl'_eval ⦋1⦌ ⦋n⦌ 1)))
    · refine (congrArg (fun x ↦ (t x).val)
        (AugmentedSimplexCategory.inr'_eval ⦋1⦌ ⦋0⦌ 0)).symm.trans ((hr 0).trans ((congrArg Fin.val
          (AugmentedSimplexCategory.inr'_eval ⦋1⦌ ⦋n⦌ (Fin.last n))).trans ?_))
      change 2 + n = 0 + n + 2
      omega

/-- A joined lifting problem over a coCartesian edge has a solution. -/
private theorem hasLift_of_isCocartesianEdge {n : ℕ}
    (P : JoinLiftingProblem (stdSimplex.δ (1 : Fin 2)) (boundary.{u} n).ι p)
    (h : IsCocartesianEdge p P.leftVertex) : P.HasLift := by
  obtain ⟨α, β, e, po, hα, hβ, hαe, -⟩ := exists_firstOuterHorn_pushout.{u} n
  let d := po.desc P.right P.left P.w
  have hd₁ : α ≫ d = P.right := po.inl_desc _ _ _
  have hd₂ : β ≫ d = P.left := po.inr_desc _ _ _
  have sq : CommSq d (horn (0 + n + 2) 0).ι p (e.inv ≫ P.base) := ⟨by
    apply po.hom_ext
    · rw [reassoc_of% hd₁, reassoc_of% hα, Iso.hom_inv_id_assoc, P.w_right]
    · rw [reassoc_of% hd₂, reassoc_of% hβ, Iso.hom_inv_id_assoc, P.w_left]⟩
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := (isCocartesianEdge_iff_hasLift_firstOuterHorn p _).1 h n sq (by
    rw [← hαe, Category.assoc, hd₁]
    rfl)
  refine ⟨e.hom ≫ l, ?_, ?_, ?_⟩
  · rw [← reassoc_of% hβ, hl₁, hd₂]
  · rw [← reassoc_of% hα, hl₁, hd₁]
  · rw [Category.assoc, hl₂, Iso.hom_inv_id_assoc]

/-- A joined lifting problem has a solution if its base factors through a map `b` such that the
edge is coCartesian in the base change along `b`. -/
private theorem hasLift_of_isCocartesianEdgeOver {n : ℕ}
    (P : JoinLiftingProblem (stdSimplex.δ (1 : Fin 2)) (boundary.{u} n).ι p) {b : B ⟶ S}
    {g : simplicialJoin (Δ[1] : SSet.{u}) Δ[n] ⟶ B} (hg : g ≫ b = P.base)
    (h : IsCocartesianEdgeOver p b P.leftVertex (simplicialJoinInl _ _ ≫ g)) : P.HasLift := by
  obtain ⟨w, h⟩ := h
  obtain ⟨x, hx, hx'⟩ : ∃ x, x ≫ pullback.fst p b = P.left ∧ x ≫ pullback.snd p b =
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ g :=
    ⟨pullback.lift _ _ (by rw [Category.assoc, hg]; exact P.w_left.symm),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨y, hy, hy'⟩ : ∃ y, y ≫ pullback.fst p b = P.right ∧ y ≫ pullback.snd p b =
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ (boundary.{u} n).ι) ≫ g :=
    ⟨pullback.lift _ _ (by rw [Category.assoc, hg]; exact P.w_right.symm),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  let Q : JoinLiftingProblem (stdSimplex.δ (1 : Fin 2)) (boundary.{u} n).ι (pullback.snd p b) :=
    { left := x
      right := y
      base := g
      w := by
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, hx, hy]
          exact P.w
        · rw [Category.assoc, Category.assoc, hx', hy', simplicialJoin_map_comp_map_assoc,
            simplicialJoin_map_comp_map_assoc]
          simp only [Category.id_comp, Category.comp_id]
      w_left := hx'.symm
      w_right := hy'.symm }
  have hQ : Q.leftVertex = pullback.lift P.leftVertex (simplicialJoinInl _ _ ≫ g) w := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, JoinLiftingProblem.leftVertex, Category.assoc, hy]
      rfl
    · rw [pullback.lift_snd, JoinLiftingProblem.leftVertex, Category.assoc, hy',
        ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  obtain ⟨l, h₁, h₂, h₃⟩ := hasLift_of_isCocartesianEdge Q (hQ ▸ h)
  refine ⟨l ≫ pullback.fst p b, ?_, ?_, ?_⟩
  · rw [← Category.assoc, h₁]
    exact hx
  · rw [← Category.assoc, h₂]
    exact hy
  · rw [Category.assoc, pullback.condition, ← Category.assoc, h₃]
    exact hg

/-- The homotopy on a simplex from the identity to the constant map at the last vertex. It is
constant at the last vertex. -/
private theorem exists_lastVertex_contraction (n : ℕ) :
    ∃ H : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n], ι₀ ≫ H = 𝟙 _ ∧
      ι₁ ≫ H = stdSimplex.isTerminalObj₀.from _ ≫
        SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) ∧
      (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ Δ[n]) ▷ Δ[1] ≫ H =
        fst _ _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
  let H : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] :=
    { app k := ↾fun z ↦ stdSimplex.objEquiv.symm (SimplexCategory.mkHom
        { toFun i := if (stdSimplex.objEquiv z.2).toOrderHom i = 0 then
            (stdSimplex.objEquiv z.1).toOrderHom i else Fin.last n
          monotone' i j hij := by
            dsimp only
            have h₂ := (stdSimplex.objEquiv z.2).toOrderHom.monotone hij
            split_ifs with hi hj hj
            · exact (stdSimplex.objEquiv z.1).toOrderHom.monotone hij
            · exact Fin.le_last _
            · exact absurd (Fin.le_zero_iff.1 (hj ▸ h₂)) hi
            · exact le_rfl })
      naturality _ _ _ := rfl }
  refine ⟨H, ?_, ?_, ?_⟩
  · ext k z
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact ite_eq_left (e := Fin.last n) (rfl : (0 : Fin 2) = 0)
  · ext k z
    exact stdSimplex.objEquiv.injective rfl
  · ext k z
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact ite_self _

/-- A joined lifting problem has a solution if the edge is coCartesian in the base change along a
map through which the restriction of the base to `Δ[1]` and the last vertex factors. -/
private theorem hasLift_of_isCocartesianEdgeOver_lastVertex [InnerFibration p] {n : ℕ}
    (P : JoinLiftingProblem (stdSimplex.δ (1 : Fin 2)) (boundary.{u} n).ι p) {b : B ⟶ S}
    {r : simplicialJoin (Δ[1] : SSet.{u}) Δ[0] ⟶ B}
    (hr : r ≫ b = simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ
      (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[0] : SSet.{u}) ⟶ Δ[n])) ≫ P.base)
    (h : IsCocartesianEdgeOver p b P.leftVertex (simplicialJoinInl _ _ ≫ r)) : P.HasLift := by
  obtain _ | m := n
  · refine hasLift_of_isCocartesianEdgeOver P (g := r) (hr.trans ?_) h
    rw [show (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 0)) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) =
      𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _, simplicialJoin_map_id, Category.id_comp]
  let q := simplicialUndercategoryRelativeComparison (stdSimplex.δ (1 : Fin 2)) P.leftVertex p
  have hq : IsLeftFibration q := isLeftFibration_simplicialUndercategoryRelativeComparison _ _ _
  have sq := P.underCommSq
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[m + 1] :=
    SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (m + 1)))
  obtain ⟨H, h₀, h₁, hi⟩ := exists_lastVertex_contraction.{u} (m + 1)
  let q' := pullback.snd q P.underBottom
  have hq' : IsLeftFibration q' := fun k i hi ↦ by
    have := hq k i hi
    exact (IsPullback.of_hasPullback q P.underBottom).hasLiftingProperty _
  have hq'' := (isCocartesianFibration_iff_exists_isCocartesianEdge q').1 hq'.isCocartesianFibration
  have := hq''.1
  obtain ⟨a, ha, ha'⟩ : ∃ a, a ≫ pullback.fst q P.underBottom = P.underTop ∧
      a ≫ q' = (boundary (m + 1)).ι :=
    ⟨pullback.lift _ _ sq.w, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hv : SSet.const (boundaryLastVertex m) ≫ (boundary (m + 1)).ι = v := rfl
  let x₁ : (Δ[0] : SSet.{u}) ⟶ pullback q' v :=
    pullback.lift (SSet.const (boundaryLastVertex m) ≫ a) (𝟙 _) (by
      rw [Category.assoc, ha', hv, Category.id_comp])
  have hx₁ : x₁ ≫ pullback.fst q' v = SSet.const (boundaryLastVertex m) ≫ a :=
    pullback.lift_fst _ _ _
  have key := isRelativelyFinal_of_isPullback h₀ h₁ hi (fun x ↦ ?_)
    (IsPullback.of_hasPullback q' v) (fun k ↦ ⟨fun {f g} sq' ↦ ?_⟩) (SSet.yonedaEquiv x₁)
  · obtain ⟨l, hl, hl'⟩ := key m a (𝟙 _) (by rw [ha', Category.comp_id])
      (congrArg SSet.yonedaEquiv hx₁).symm
    refine JoinLiftingProblem.hasLift_of_underCommSq P
      (CommSq.HasLift.mk' ⟨l ≫ pullback.fst _ _, ?_, ?_⟩)
    · rw [reassoc_of% hl, ha]
    · rw [Category.assoc, pullback.condition, reassoc_of% hl']
  · exact hq''.2 (lift (SSet.const (q'.app (op ⦋0⦌) x)) (𝟙 _) ≫ H) (SSet.const x) (by
      have h : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const (q'.app (op ⦋0⦌) x)) (𝟙 Δ[1]) =
          SSet.const (q'.app (op ⦋0⦌) x) ≫ ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, lift_fst, ι₀_fst, Category.comp_id, SSet.comp_const]
        · rw [Category.assoc, Category.assoc, lift_snd, ι₀_snd, Category.comp_id, SSet.comp_const,
            stdSimplex.δ_one_eq_const]
      rw [SSet.const_comp, reassoc_of% h, h₀, Category.comp_id])
  · have sq'' : CommSq (f ≫ pullback.fst q' v ≫ pullback.fst q P.underBottom)
        (boundary (k + 1)).ι q (g ≫ v ≫ P.underBottom) := ⟨by
      rw [Category.assoc, Category.assoc, pullback.condition, ← reassoc_of% sq'.w,
        ← pullback.condition_assoc]⟩
    have hl : (JoinLiftingProblem.ofUndercategory sq'').HasLift := by
      refine hasLift_of_isCocartesianEdgeOver _ (b := b)
        (g := simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ g) ≫ r) ?_ ?_
      · refine (Category.assoc _ _ _).trans ?_
        rw [hr, simplicialJoin_map_comp_map_assoc, Category.id_comp]
        change _ = (simplicialUndercategoryHomEquiv (P.leftVertex ≫ p) _
          ((g ≫ v ≫ P.underBottom) ≫ pullback.snd _ _)).val
        rw [Category.assoc, Category.assoc, JoinLiftingProblem.underBottom, pullback.lift_snd,
          simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_naturality,
          simplicialJoin_map_comp_map_assoc, Category.id_comp, JoinLiftingProblem.underBottomBase,
          Equiv.apply_symm_apply]
      · have h₁ : (JoinLiftingProblem.ofUndercategory sq'').leftVertex = P.leftVertex :=
          (simplicialUndercategoryHomEquiv P.leftVertex _ _).property
        have h₂ : simplicialJoinInl (Δ[1] : SSet.{u}) Δ[k + 1] ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ g) ≫ r =
              simplicialJoinInl _ _ ≫ r := by
          rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
        rw [h₁, h₂]
        exact h
    obtain ⟨⟨l, hl₁, hl₂⟩⟩ := JoinLiftingProblem.hasLift_of_ofUndercategory sq'' hl
    refine CommSq.HasLift.mk' ⟨pullback.lift (pullback.lift l (g ≫ v) ?_) g ?_, ?_, ?_⟩
    · rw [hl₂, Category.assoc]
    · exact pullback.lift_snd _ _ _
    · apply pullback.hom_ext
      · apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, hl₁]
        · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
          rw [← reassoc_of% sq'.w, ← pullback.condition]
      · rw [Category.assoc, pullback.lift_snd, sq'.w]
    · exact pullback.lift_snd _ _ _

/-- The case of a horn of dimension `0 + n + 2`. -/
private theorem exists_lift_horn_aux [InnerFibration p] (n : ℕ)
    {d : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X} {c : Δ[0 + n + 2] ⟶ S}
    (w : d ≫ p = (horn (0 + n + 2) 0).ι ≫ c)
    (h : IsCocartesianEdgeOver p (SSet.yonedaEquiv.symm
      (stdSimplex.triangle 0 1 (Fin.last (0 + n + 2)) (by simp) (Fin.le_last _)) ≫ c)
      (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ d) (stdSimplex.δ 2)) :
    ∃ l : Δ[0 + n + 2] ⟶ X, (horn (0 + n + 2) 0).ι ≫ l = d ∧ l ≫ p = c := by
  obtain ⟨α, β, e, po, hα, hβ, hαe, he⟩ := exists_firstOuterHorn_pushout.{u} n
  let P : JoinLiftingProblem (stdSimplex.δ (1 : Fin 2)) (boundary.{u} n).ι p :=
    { left := β ≫ d
      right := α ≫ d
      base := e.hom ≫ c
      w := po.w_assoc d
      w_left := by rw [Category.assoc, w, reassoc_of% hβ]
      w_right := by rw [Category.assoc, w, reassoc_of% hα] }
  have hP : P.leftVertex = LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ d := by
    rw [← hαe, Category.assoc]
    rfl
  have hi : simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom = stdSimplex.δ 2 :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 1 0).trans (congrArg
      stdSimplex.map (by decide))
  obtain ⟨l, h₁, h₂, h₃⟩ := hasLift_of_isCocartesianEdgeOver_lastVertex P
    (b := SSet.yonedaEquiv.symm
      (stdSimplex.triangle 0 1 (Fin.last (0 + n + 2)) (by simp) (Fin.le_last _)) ≫ c)
    (r := (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom) (by
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) he.symm) |>.trans
        (Category.assoc _ _ _)) (by rw [hP, hi]; exact h)
  refine ⟨e.inv ≫ l, ?_, ?_⟩
  · apply po.hom_ext
    · rw [reassoc_of% hα, Iso.hom_inv_id_assoc, h₂]
    · rw [reassoc_of% hβ, Iso.hom_inv_id_assoc, h₁]
  · rw [Category.assoc, h₃, Iso.inv_hom_id_assoc]

/-- The case of a horn of dimension `D = 0 + n + 2`. -/
private theorem exists_lift_horn_aux' [InnerFibration p] {D n : ℕ} (hD : D = 0 + n + 2)
    {i : Fin (D + 1)} (hi : i.val = 0) {d : (Λ[D, i] : SSet.{u}) ⟶ X} {c : Δ[D] ⟶ S}
    (w : d ≫ p = (horn D i).ι ≫ c) {t : ⦋2⦌ ⟶ ⦋D⦌} (ht₀ : (t.toOrderHom 0).val = 0)
    (ht₁ : (t.toOrderHom 1).val = 1) (ht₂ : (t.toOrderHom 2).val = D)
    {e : Δ[1] ⟶ (Λ[D, i] : SSet.{u})} (he : e ≫ (horn D i).ι = stdSimplex.δ 2 ≫ stdSimplex.map t)
    (h : IsCocartesianEdgeOver p (stdSimplex.map t ≫ c) (e ≫ d) (stdSimplex.δ 2)) :
    ∃ l : Δ[D] ⟶ X, (horn D i).ι ≫ l = d ∧ l ≫ p = c := by
  subst hD
  obtain rfl : i = 0 := Fin.ext hi
  have ht : stdSimplex.map t = SSet.yonedaEquiv.symm
      (stdSimplex.triangle 0 1 (Fin.last (0 + n + 2)) (by simp) (Fin.le_last _)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_map, Equiv.apply_symm_apply]
    apply stdSimplex.ext
    intro k
    apply Fin.ext
    fin_cases k
    · exact ht₀
    · exact ht₁
    · exact ht₂
  have hee : e = LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n := by
    rw [← cancel_mono (horn (0 + n + 2) 0).ι, he,
      LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι]
    refine (stdSimplex.map_comp (SimplexCategory.δ 2) t).symm.trans (congrArg stdSimplex.map ?_)
    ext k : 3
    apply Fin.ext
    fin_cases k
    · exact ht₀
    · exact ht₁
  rw [ht, hee] at h
  exact exists_lift_horn_aux n w h

/-- Let `p` be an inner fibration. A lifting problem of the horn `Λ[n + 2, 0]` against `p` has a
solution if the first edge of the horn is coCartesian in the base change of `p` to the 2-simplex
with the vertices 0, 1 and `n + 2`. -/
theorem exists_lift_horn_of_isCocartesianEdgeOver [InnerFibration p] {n : ℕ}
    {d : (Λ[n + 2, 0] : SSet.{u}) ⟶ X} {c : Δ[n + 2] ⟶ S} (w : d ≫ p = (horn (n + 2) 0).ι ≫ c)
    {e : Δ[1] ⟶ (Λ[n + 2, 0] : SSet.{u})} (he : e ≫ (horn (n + 2) 0).ι = stdSimplex.δ 2 ≫
      SSet.yonedaEquiv.symm (stdSimplex.triangle 0 1 (Fin.last _) (by simp) (Fin.le_last _)))
    (h : IsCocartesianEdgeOver p (SSet.yonedaEquiv.symm
      (stdSimplex.triangle 0 1 (Fin.last _) (by simp) (Fin.le_last _)) ≫ c) (e ≫ d)
        (stdSimplex.δ 2)) :
    ∃ l : Δ[n + 2] ⟶ X, (horn (n + 2) 0).ι ≫ l = d ∧ l ≫ p = c :=
  exists_lift_horn_aux' (n := n) (by omega) rfl w
    (t := stdSimplex.objEquiv.{u} (stdSimplex.triangle 0 1 (Fin.last _) (by simp) (Fin.le_last _)))
    rfl rfl rfl he h

end HigherAlgebra.Quasicategory
