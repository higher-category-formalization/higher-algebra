module

public import HigherAlgebra.Nerve.Integers
public import HigherAlgebra.Stable.TruncationPair
public import HigherToposTheory.Chapter4.CoproductColimits
import HigherAlgebra.Limits.OneDimensionalColimits
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.Towers
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter5.SequentialDiagramComparison
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.SaturatedPushoutSquares

/-!
# Colimits of sequences in a stable quasicategory with a t-structure

Let `D` be a stable quasicategory with a t-structure `(P, Q)`. Assume that countable families of
objects of `D` have coproducts, and that a coproduct of a countable family in `Q` is in `Q`. We show
that each diagram `F : ℤ ⟶ D` has a colimit, and that this colimit is in `Q[1]` if `F m` is in `Q`
for all large `m` (`IsTStructure.exists_isColimitDiagram_intNerve`).

The colimit of `F` is the colimit of the sequence `F N ⟶ F (N + 1) ⟶ …`. The shape of this sequence
has dimension one, so its colimit is a pushout of coproducts of the objects `F m` with `m ≥ N`. A
pushout of objects in `Q` is in `Q[1]` (`IsTStructure.shift_one_of_isPushoutSquare`).
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Nerve HigherAlgebra.Pointed
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {D : SSet.{u}} [D.Quasicategory] {P Q : ObjectProperty D.HomotopyCategory}

/-- Let `(P, Q)` be a t-structure on a stable quasicategory. If three objects of a pushout square
are in `Q`, the pushout is in `Q[1]`. -/
theorem IsTStructure.shift_one_of_isPushoutSquare (hD : IsStable D) (h : IsTStructure P Q)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D} (hσ : IsPushoutSquare σ)
    (h₀ : Q (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))))
    (h₁ : Q (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))))
    (h₂ : Q (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)))) :
    shift Q 1 (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) := by
  obtain ⟨T, hT, hl, ho⟩ := exists_prism_isFiberSequence
    ((hD.isPushoutSquare_iff_isPullbackSquare σ).1 hσ) (hD.2.1 _).1
  obtain ⟨f, g, hfg⟩ := hl.exists_hasFiberSequence
  obtain ⟨f', g', hfg'⟩ := ho.exists_hasFiberSequence
  have hv (x y : ((Δ[2] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋0⦌) (hx : x = y)
      {R : ObjectProperty D.HomotopyCategory} (hy : R (mk (T.app _ y))) : R (mk (T.app _ x)) :=
    hx ▸ hy
  have h₀₁ := h.shift_right_mono hD zero_le_one
  rw [← shift_zero hD h.2.1] at h₀ h₁ h₂
  subst hT
  have ha := h.shift_right_first hD hfg
    (hv _ _ (Prod.ext (SSet.stdSimplex.ext _ _ fun _ ↦ rfl) rfl) h₀)
    (hv _ _ (Prod.ext (SSet.stdSimplex.ext _ _ fun _ ↦ rfl) rfl) (h₀₁ _ h₂))
  exact hv _ _ (Prod.ext (SSet.stdSimplex.ext _ _ fun _ ↦ rfl) rfl) (h.shift_right_last hD hfg'
    (hv _ _ (Prod.ext (SSet.stdSimplex.ext _ _ fun _ ↦ rfl) rfl) ha)
    (hv _ _ (Prod.ext (SSet.stdSimplex.ext _ _ fun _ ↦ rfl) rfl) (h₀₁ _ h₁)))

private theorem exists_isColimitDiagram_span (hD : IsStable D) (s : (Λ[2, 0] : SSet.{u}) ⟶ D) :
    ∃ c : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ D,
      simplicialRightConeDiagram.app _ ≫ c = s ∧ IsColimitDiagram c := by
  obtain ⟨c, hc⟩ := hD.exists_isInfinityColimit s
  exact ⟨_, (simplicialUndercategoryVertexEquiv s c).property,
    (isInfinityColimit_iff_isColimitDiagram s c).1 hc⟩

private theorem exists_horn_vertex (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋0⦌)
    (hv : v ≠ squareShapeVertex 1 1) :
    ∃ w, (simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.{u}.hom).app (op ⦋0⦌) w = v := by
  have h := ConcreteCategory.congr_hom (congr_app horn20RightConeIsoSquare.{u}.inv_hom_id
    (op ⦋0⦌)) v
  rcases simplicialJoin_vertex_mem_range _ _
    (horn20RightConeIsoSquare.{u}.inv.app (op ⦋0⦌) v) with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact ⟨w, (congrArg _ hw).trans h⟩
  · refine (hv ?_).elim
    refine h.symm.trans ?_
    refine (congrArg (horn20RightConeIsoSquare.{u}.hom.app (op ⦋0⦌)) hw).symm.trans ?_
    refine (congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ _ ↦ k.app (op ⦋0⦌) w)
      SaturatedPushoutSquares.inr_horn20RightConeIsoSquare).trans ?_
    exact (SSet.yonedaEquiv_const _).symm.trans (by rfl)

private theorem IsTStructure.shift_one_rightConePoint (hD : IsStable D) (h : IsTStructure P Q)
    {c : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ D} (hc : IsColimitDiagram c)
    (hs : ∀ v, Q (mk ((simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) v))) :
    shift Q 1 (mk (rightConePoint c)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, horn20RightConeIsoSquare.hom ≫ σ = c :=
    ⟨horn20RightConeIsoSquare.inv ≫ c, Iso.hom_inv_id_assoc _ _⟩
  subst hσ
  have key : rightConePoint (horn20RightConeIsoSquare.hom ≫ σ) =
      σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
    refine (congrArg (fun k ↦ SSet.yonedaEquiv (k ≫ σ))
      SaturatedPushoutSquares.inr_horn20RightConeIsoSquare).trans ?_
    change SSet.yonedaEquiv (SSet.const (squareShapeVertex 1 1) ≫ σ) = _
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
  have hv (v) (h : v ≠ squareShapeVertex 1 1) : Q (mk (σ.app (op ⦋0⦌) v)) := by
    obtain ⟨w, rfl⟩ := exists_horn_vertex v h
    exact hs w
  have hne {i j : Fin 2} (h : i = 0 ∨ j = 0) :
      squareShapeVertex.{u} i j ≠ squareShapeVertex 1 1 := by
    intro e
    have h₁ : i = 1 := SSet.stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.fst e)
    have h₂ : j = 1 := SSet.stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.snd e)
    subst h₁ h₂
    exact absurd h (by decide)
  rw [key]
  exact h.shift_one_of_isPushoutSquare hD hc (hv _ (hne (.inl rfl))) (hv _ (hne (.inr rfl)))
    (hv _ (hne (.inl rfl)))

/-! ### Diagrams on the integers -/

private theorem monotone_add (N : ℤ) : Monotone fun n : ℕ ↦ (ULift.up (N + n) : ULift.{u} ℤ) :=
  fun a b h ↦ by
    change N + a ≤ N + b
    omega

/-- The sequence `N ⟶ N + 1 ⟶ …` in the integers. -/
private def tail (N : ℤ) : (natSpine.{u} : SSet.{u}) ⟶ intNerve.{u} :=
  natSpine.{u}.ι ≫ nerveMap (natSequenceFunctor (monotone_add N))

private theorem isCofinal_tail (N : ℤ) : IsCofinal (tail.{u} N) :=
  isCofinal_natSpine_natSequenceFunctor (monotone_add N) fun b ↦ ⟨(b.down - N).toNat, by
    change b.down ≤ N + ((b.down - N).toNat : ℤ)
    omega⟩

private theorem exists_tail_app (N : ℤ) (v : (natSpine.{u} : SSet.{u}) _⦋0⦌) :
    ∃ m, N ≤ m ∧ (tail N).app (op ⦋0⦌) v = intVertex m :=
  ⟨N + (v.val.obj 0).down, by omega, nerve.ext_of_isThin (by funext k; fin_cases k; rfl)⟩

private theorem countable_of_hasCardinalLT {I : Type u}
    (h : HasCardinalLT I (Order.succ Cardinal.aleph0.{0})) : Countable I := by
  rw [HasCardinalLT, Cardinal.lift_succ, Order.lt_succ_iff] at h
  rw [← Cardinal.mk_le_aleph0_iff, ← Cardinal.lift_le.{0}]
  simpa using h

/-- Let `(P, Q)` be a t-structure on a stable quasicategory `D`. Assume that each countable family
of objects has a coproduct, and that it is in `Q` if the objects are in `Q`. Then each diagram
`F : ℤ ⟶ D` has a colimit cone, and its cone point is in `Q[1]` if there is an `N` such that `F m`
is in `Q` for all `m ≥ N`. -/
theorem IsTStructure.exists_isColimitDiagram_intNerve (hD : IsStable D) (h : IsTStructure P Q)
    (hc : ∀ (J : Type u) [Countable J] (X : J → D _⦋0⦌),
      ∃ c : simplicialRightCone (nerve (Discrete J)) ⟶ D,
        simplicialRightConeDiagram.app _ ≫ c = discreteDiagram X ∧ IsColimitDiagram c ∧
          ((∀ j, Q (mk (X j))) → Q (mk (rightConePoint c))))
    (F : intNerve.{u} ⟶ D) :
    ∃ c : simplicialRightCone intNerve.{u} ⟶ D,
      simplicialRightConeDiagram.app _ ≫ c = F ∧ IsColimitDiagram c ∧
        ∀ N : ℤ, (∀ m, N ≤ m → Q (mk (F.app (op ⦋0⦌) (intVertex m)))) →
          shift Q 1 (mk (rightConePoint c)) := by
  have hN : HasCardinalLT (natSpine.{u} : SSet.{u}).N (Order.succ Cardinal.aleph0.{0}) :=
    hasCardinalLT_natSpine (Order.lt_succ _)
  obtain ⟨d, h₁, h₂, -⟩ := Limits.exists_isColimitDiagram_of_hasDimensionLT_two (Order.le_succ _)
    (B := ⊤) (B' := ⊤) (fun I hI X _ ↦ by
      have := countable_of_hasCardinalLT hI
      obtain ⟨c, h₁, h₂, -⟩ := hc I X
      exact ⟨c, h₁, h₂, trivial⟩)
    (fun s _ ↦ by
      obtain ⟨c, h₁, h₂⟩ := exists_isColimitDiagram_span hD s
      exact ⟨c, h₁, h₂, trivial⟩) hN (tail 0 ≫ F) fun _ ↦ trivial
  obtain ⟨c, hcF, hcol⟩ :=
    exists_colimitDiagram_of_cofinal_restriction (isCofinal_tail 0) F h₁ h₂
  refine ⟨c, hcF, hcol, fun N hF ↦ ?_⟩
  obtain ⟨d, h₁, h₂, h₃⟩ := Limits.exists_isColimitDiagram_of_hasDimensionLT_two (Order.le_succ _)
    (B := Q) (B' := shift Q 1) (fun I hI X hX ↦ by
      have := countable_of_hasCardinalLT hI
      obtain ⟨c, h₁, h₂, h₃⟩ := hc I X
      exact ⟨c, h₁, h₂, h₃ hX⟩)
    (fun s hs ↦ by
      obtain ⟨c, h₁, h₂⟩ := exists_isColimitDiagram_span hD s
      exact ⟨c, h₁, h₂, h.shift_one_rightConePoint hD h₂ (by rwa [h₁])⟩) hN (tail N ≫ F) fun v ↦ by
        obtain ⟨m, hm, e⟩ := exists_tail_app N v
        exact (congrArg (fun y ↦ Q (mk (F.app (op ⦋0⦌) y))) e).mpr (hF m hm)
  have base : simplicialRightConeDiagram.app _ ≫ simplicialRightConeFunctor.map (tail N) ≫ c =
      tail N ≫ F := by
    rw [← hcF, ← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
    rfl
  have hk : simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map (tail N) =
      simplicialRightConePoint.app intNerve.{u} :=
    (simplicialRightConePoint.naturality (tail N)).symm.trans (Category.id_comp _)
  have apex : rightConePoint (simplicialRightConeFunctor.map (tail N) ≫ c) = rightConePoint c :=
    congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) hk))
  obtain ⟨e⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base h₂
    (((isCofinal_tail N).isColimitDiagram_reindex_iff c).2 hcol)
    ((congrArg (AreHomotopic · _) (h₁.trans base.symm)).mpr (AreHomotopic.refl _))
  have := (isClosedUnderIsomorphisms_shift hD h.2.1 1).of_iso e h₃
  rw [← apex]
  exact this

end HigherAlgebra.Stable
