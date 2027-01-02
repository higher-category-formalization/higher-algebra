module

public import HigherAlgebra.Monoidal.RelativeTensorFunctor.OperadicColimitsForward
public import HigherAlgebra.Operad.ConcatenationUniqueness
import HigherAlgebra.Monoidal.RelativeTensorFunctor.WeakColimitInvariance
import HigherAlgebra.Operad.ConcatenationComparison
import HigherAlgebra.Operad.ConcatenationProjections

/-!
# Operadic colimits and strict concatenation

A functor which adds a fixed object on the right has coCartesian projections to its factors. Hence
it agrees with a strict binary concatenation functor up to equivalence. As a consequence, the
operadic colimit condition for a cone can be tested with a strict binary concatenation functor, and
it depends only on the cone up to equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Operad.ConcatenationUniqueness
open HigherAlgebra.Operad.SmashPattern (Decomposition ordinary)
open HigherAlgebra.Operad.StrictConcatenation (IsConcat actSub)
open HigherToposTheory (AreHomotopic)
open LeanFormalizations.Quasicategories (simplicialJoin)
open scoped Simplicial

universe u

namespace HigherAlgebra.Monoidal.RelativeTensorFunctor

noncomputable section

private theorem finProj₁_eq_some_iff {m n : ℕ} (k : Fin m) (x : Fin (m + n)) :
    (if h : x.val < m then some (ULift.up.{u} (⟨x.val, h⟩ : Fin m)) else none) = some ⟨k⟩ ↔
      Fin.castAdd n k = x := by
  split_ifs with h
  · simp [Fin.ext_iff, eq_comm]
  · simpa [Fin.ext_iff] using fun h' : k.val = x.val ↦ h (h' ▸ k.isLt)

private theorem finProj₂_eq_some_iff {m n : ℕ} (k : Fin n) (x : Fin (m + n)) :
    (if h : m ≤ x.val then some (ULift.up.{u} (⟨x.val - m, by omega⟩ : Fin n)) else none) =
      some ⟨k⟩ ↔ Fin.natAdd m k = x := by
  split_ifs with h
  · simp only [Option.some.injEq, ULift.up.injEq, Fin.ext_iff, Fin.val_natAdd]
    omega
  · simp only [Fin.ext_iff, Fin.val_natAdd, false_iff]
    omega

/-- The two projections of the sum of two finite pointed sets, as one family. -/
private def finProj (M N : FinitePointed.{u}) :
    ∀ j : Fin 2, FinitePointed.obj (M.arity + N.arity) ⟶ ![M, N] j :=
  Fin.cons (finProj₁ M N) (Fin.cons (finProj₂ M N) finZeroElim)

private theorem decomposition_finProj (M N : FinitePointed.{u}) :
    Decomposition (fun i : ULift.{u} (Fin 2) ↦ finProj M N i.down) := by
  let α : ∀ j : Fin 2, ordinary (![M, N] j) → Fin (M.arity + N.arity) :=
    Fin.cons (fun k ↦ Fin.castAdd _ k.down) (Fin.cons (fun k ↦ Fin.natAdd _ k.down) finZeroElim)
  have hα : ∀ (j : Fin 2) (k : ordinary (![M, N] j)) (x : Fin (M.arity + N.arity)),
      (finProj M N j).toFun (some ⟨x⟩) = some k ↔ α j k = x :=
    Fin.forall_fin_two.2 ⟨fun k x ↦ finProj₁_eq_some_iff k.down x,
      fun k x ↦ finProj₂_eq_some_iff k.down x⟩
  have hlt (k : ordinary M) (l : ordinary N) : α 0 k ≠ α 1 l := fun h ↦ by
    have := congrArg Fin.val h
    change k.down.val = M.arity + l.down.val at this
    have := k.down.isLt
    omega
  let β (s : Σ i : ULift.{u} (Fin 2), ordinary (![M, N] i.down)) :
      ordinary (FinitePointed.obj (M.arity + N.arity)) := ⟨α s.1.down s.2⟩
  have hβ : Function.Bijective β := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rintro ⟨⟨i⟩, k⟩ ⟨⟨j⟩, l⟩ h
      have h' : α i k = α j l := congrArg ULift.down h
      have hij : i = j := by
        clear h
        revert i j
        exact Fin.forall_fin_two.2 ⟨fun k ↦ Fin.forall_fin_two.2
          ⟨fun _ _ ↦ rfl, fun l h ↦ (hlt k l h).elim⟩, fun k ↦ Fin.forall_fin_two.2
          ⟨fun l h ↦ (hlt l k h.symm).elim, fun _ _ ↦ rfl⟩⟩
      subst hij
      obtain rfl : k = l := Option.some.inj (((hα i k _).2 rfl).symm.trans ((hα i l _).2 h'.symm))
      rfl
    · exact Fin.addCases (motive := fun x ↦ ∃ s, β s = ⟨x⟩) (fun k ↦ ⟨⟨⟨0⟩, ⟨k⟩⟩, rfl⟩)
        (fun k ↦ ⟨⟨⟨1⟩, ⟨k⟩⟩, rfl⟩) x.down
  refine ⟨fun i k ↦ ⟨some ⟨α i.down k⟩, (hα _ _ _).2 rfl, ?_⟩, Equiv.ofBijective β hβ,
    fun s ↦ (hα _ _ _).2 rfl⟩
  rintro (_ | x) hx
  · exact (Option.some_ne_none k (hx.symm.trans (finProj M N i.down).map_point)).elim
  · exact congrArg (fun y ↦ some (ULift.up y)) ((hα _ _ _).1 hx).symm

variable {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}

/-- The isomorphism between the two descriptions of the active subcomplex. -/
@[expose] def activeSubcomplexIso (p : X ⟶ FinitePointed.nerve.{u}) :
    (activeSubcomplex p : SSet.{u}) ≅ (actSub p : SSet.{u}) :=
  Subcomplex.eqToIso (activeSubcomplex_eq_actSub p)

/-- The isomorphism is compatible with the inclusions. -/
@[reassoc (attr := simp)]
theorem activeSubcomplexIso_hom_ι (p : X ⟶ FinitePointed.nerve.{u}) :
    (activeSubcomplexIso p).hom ≫ (actSub p).ι = (activeSubcomplex p).ι := by
  rfl

/-- The inverse of the isomorphism is compatible with the inclusions. -/
@[reassoc (attr := simp)]
theorem activeSubcomplexIso_inv_ι (p : X ⟶ FinitePointed.nerve.{u}) :
    (activeSubcomplexIso p).inv ≫ (activeSubcomplex p).ι = (actSub p).ι := by
  rfl

/-- Each vertex of a simplicial set over the category of finite pointed sets is active. -/
theorem mem_actSub_vertex (p : X ⟶ FinitePointed.nerve.{u}) (x : X _⦋0⦌) :
    x ∈ (actSub p).obj (op ⦋0⦌) := by
  intro α
  obtain ⟨M, hM⟩ := ComposableArrows.mk₀_surjective (p.app (op ⦋0⦌) x)
  refine ⟨M, M, 𝟙 M, SSet.yonedaEquiv.injective ?_, rfl⟩
  obtain rfl : α = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
    ext i
    exact congrArg Fin.val (Fin.eq_zero _)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, NatTrans.naturality_apply, hM]
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  exact nerve.σ₀_mk₀_eq M

/-- A functor which adds the object `Y` on the right has coCartesian projections to the identity
and to the constant map with value `Y`. -/
theorem isAddRightFunctor.hasProjectionData {Y : X _⦋0⦌}
    {G : (activeSubcomplex p : SSet.{u}) ⟶ (activeSubcomplex p : SSet.{u})}
    (hG : isAddRightFunctor p Y G) :
    ∃ β, HasProjectionData p (G ≫ (activeSubcomplex p).ι) (G ≫ (activeSubcomplex p).ι ≫ p)
      (fun i : Fin 2 ↦ if i = 0 then (activeSubcomplexIso p).hom else
        SSet.const ⟨Y, mem_actSub_vertex p Y⟩) β := by
  obtain ⟨N, hN, π₁, π₂, h, -⟩ := hG
  let π : Fin 2 → ((activeSubcomplex p : SSet.{u}) ⊗ Δ[1] ⟶ X) := ![π₁.h, π₂.h]
  refine ⟨fun i ↦ π i ≫ p, Category.assoc _ _ _, fun d ↦ ?_, fun i ↦ ⟨π i, ?_, ?_, rfl, ?_⟩⟩
  · obtain ⟨M, hM⟩ := ComposableArrows.mk₀_surjective (p.app (op ⦋0⦌) d.1)
    obtain ⟨h₀, h₁, -, h₂, -⟩ := h d M hM
    exact ⟨_, _, finProj M N, h₀, decomposition_finProj M N, Fin.forall_fin_two.2 ⟨h₁, h₂⟩⟩
  · revert i
    exact Fin.forall_fin_two.2 ⟨π₁.h₀, π₂.h₀⟩
  · revert i
    exact Fin.forall_fin_two.2 ⟨π₁.h₁, π₂.h₁⟩
  · intro d
    obtain ⟨M, hM⟩ := ComposableArrows.mk₀_surjective (p.app (op ⦋0⦌) d.1)
    obtain ⟨-, -, h₁, -, h₂⟩ := h d M hM
    revert i
    exact Fin.forall_fin_two.2 ⟨h₁, h₂⟩

section Colimit

variable {O C K : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

/-- The operadic colimit condition relative to an inner fibration depends only on the cone up to
equivalence. -/
theorem isOperadicColimit_iff_of_areHomotopic [InnerFibration q]
    {c c' : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})}
    (h : AreHomotopic (c ≫ (activeSubcomplex (q ≫ r)).ι) (c' ≫ (activeSubcomplex (q ≫ r)).ι)) :
    isOperadicColimit r q c ↔ isOperadicColimit r q c' := by
  refine forall_congr' fun Y ↦ exists_congr fun G ↦ and_congr_right fun _ ↦
    isWeakOperadicColimit_iff_of_areHomotopic ?_
  simpa only [Category.assoc] using
    (areHomotopic_of_comp_activeSubcomplex_ι h).comp_right (G ≫ (activeSubcomplex (q ≫ r)).ι)

/-- A strict binary concatenation functor with one fixed factor carries an operadic colimit cone to
a weak operadic colimit cone. -/
theorem isOperadicColimit.isWeakOperadicColimit_concat [InnerFibration q]
    (hp : Operad.IsInfinityOperad (q ≫ r))
    {c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})}
    (hc : isOperadicColimit r q c)
    {F : (∏ᶜ fun _ : Fin 2 ↦ (actSub (q ≫ r) : SSet.{u})) ⟶ (actSub (q ≫ r) : SSet.{u})}
    (hF : IsConcat 2 (q ≫ r) F) (y : (actSub (q ≫ r) : SSet.{u}) _⦋0⦌) :
    isWeakOperadicColimit r q (c ≫ (activeSubcomplexIso (q ≫ r)).hom ≫
      Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 _ else SSet.const y) ≫ F ≫
        (activeSubcomplexIso (q ≫ r)).inv) := by
  obtain ⟨G, hG, hw⟩ := hc y.1
  obtain ⟨β, hβ⟩ := hG.hasProjectionData
  let g : (activeSubcomplex (q ≫ r) : SSet.{u}) ⟶
      ∏ᶜ fun _ : Fin 2 ↦ (actSub (q ≫ r) : SSet.{u}) :=
    (activeSubcomplexIso (q ≫ r)).hom ≫
      Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 _ else SSet.const y)
  have hd := (hasProjectionData_of_isConcat hF).precomp g
  have hg : (fun i ↦ g ≫ Pi.π (fun _ : Fin 2 ↦ (actSub (q ≫ r) : SSet.{u})) i) =
      fun i : Fin 2 ↦ if i = 0 then (activeSubcomplexIso (q ≫ r)).hom else
        SSet.const ⟨y.1, mem_actSub_vertex (q ≫ r) y.1⟩ := by
    funext i
    rw [Category.assoc, Pi.lift_comp_π]
    split_ifs
    · exact Category.comp_id _
    · exact SSet.comp_const _ _
  rw [hg] at hd
  refine (isWeakOperadicColimit_iff_of_areHomotopic ?_).1 hw
  have h := (areHomotopic_of_projectionData hp hβ hd).comp_left c
  simpa only [g, Category.assoc, activeSubcomplexIso_inv_ι] using h

end Colimit

end

end HigherAlgebra.Monoidal.RelativeTensorFunctor
