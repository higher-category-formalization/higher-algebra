module

public import HigherAlgebra.Module.LeftModuleObjects
public import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherAlgebra.Module.RelativeLimits
import HigherAlgebra.Quasicategory.PointConeLimits
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimitFiber
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.SmallLimitReduction

/-!
# Restriction of scalars and limits of modules over a fixed algebra

Let `q : X ⟶ nerve LeftModuleOperators` be a coCartesian fibration of ∞-operads. The map from left
modules to algebras is a Cartesian fibration, and a map of left modules is Cartesian if and only if
the underlying map of modules is an equivalence (`isCartesianFibration_forgetModule`,
`isCartesianEdge_forgetModule_iff`).

Let `A` be an algebra. Limits of modules over `A` are computed on underlying modules
(`exists_isLimitDiagram_leftModulesOver`, `isLimitDiagram_leftModulesOver_iff`), and restriction of
scalars preserves them (`isLimitDiagram_comp_of_isCartesianEdge`).
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (AreHomotopic IsCartesianEdge IsCartesianFibration IsCocartesianFibration
  IsEquivalenceEdge IsLimitDiagram simplicialJoinStdIso simplicialLeftCone
  simplicialLeftConeDiagram)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra

variable {X K : SSet.{u}} [X.Quasicategory] {q : X ⟶ nerve LeftModuleOperators.{u}}

/-! ### Restriction of scalars -/

/-- A map of left modules is Cartesian over the algebras if and only if the underlying map of
modules is an equivalence. -/
theorem isCartesianEdge_forgetModule_iff (hq : IsCocartesianFibration q)
    (hX : IsInfinityOperad (q ≫ leftModuleOperad)) (f : (Δ[1] : SSet.{u}) ⟶ LeftModules q) :
    IsCartesianEdge (forgetModule q) f ↔ IsEquivalenceEdge (f ≫ underlyingModule q) := by
  have := quasicategory_moduleFiber hq
  refine (isRelativeLimitDiagram_iff_isCartesianEdge _ f).symm.trans
    ((isRelativeLimitDiagram_forgetModule_iff hq hX _ (exists_isLimitDiagram_of_point _)).trans ?_)
  exact isLimitDiagram_iff_isEquivalenceEdge (f ≫ underlyingModule q)

/-- The map from left modules to algebras is a Cartesian fibration. -/
theorem isCartesianFibration_forgetModule (hq : IsCocartesianFibration q)
    (hX : IsInfinityOperad (q ≫ leftModuleOperad)) : IsCartesianFibration (forgetModule q) := by
  have := quasicategory_moduleFiber hq
  refine ⟨innerFibration_forgetModule hq, fun e y hy ↦ ?_⟩
  have hδ : simplicialLeftConeDiagram.app (Δ[0] : SSet.{u}) ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (0 : Fin 2) :=
    (Iso.eq_comp_inv _).1 HigherToposTheory.stdSimplex_δ_zero_joinStdIso_inv.symm
  obtain ⟨g, h₁, h₂, h₃, -⟩ := exists_isRelativeLimitDiagram_forgetModule hq hX y
    ((simplicialJoinStdIso 0 0).hom ≫ e)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e) hδ).trans hy.symm))
    (exists_isLimitDiagram_of_point _)
  refine ⟨(simplicialJoinStdIso 0 0).inv ≫ g, ?_, ?_, ?_⟩
  · rw [← h₁, ← hδ]
    exact (Category.assoc _ _ _).trans (congrArg _ (Iso.hom_inv_id_assoc _ g))
  · exact (Category.assoc _ _ _).trans ((congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·) h₂).trans
      (Iso.inv_hom_id_assoc _ _))
  · refine (isRelativeLimitDiagram_iff_isCartesianEdge _ _).1 ?_
    exact (congrArg (IsRelativeLimitDiagram (forgetModule q)) (Iso.hom_inv_id_assoc _ g)).mpr h₃

/-! ### Modules over a fixed algebra -/

variable (q) in
/-- The left modules over an algebra `A`. -/
noncomputable abbrev LeftModulesOver (A : (LeftModuleAlgebras q) _⦋0⦌) : SSet.{u} :=
  pullback (forgetModule q) (SSet.const A : (Δ[0] : SSet.{u}) ⟶ _)

variable (q) in
/-- The underlying module of a left module over `A`. -/
noncomputable abbrev underlyingModuleOver (A : (LeftModuleAlgebras q) _⦋0⦌) :
    LeftModulesOver q A ⟶ ModuleFiber q :=
  pullback.fst (forgetModule q) (SSet.const A) ≫ underlyingModule q

variable {A B : (LeftModuleAlgebras q) _⦋0⦌}

/-- A cone of modules over `A` is a limit if the underlying cone of modules is a limit. -/
theorem isLimitDiagram_leftModulesOver_of_comp (hq : IsCocartesianFibration q)
    (hX : IsInfinityOperad (q ≫ leftModuleOperad)) (p : simplicialLeftCone K ⟶ LeftModulesOver q A)
    (h : IsLimitDiagram (p ≫ underlyingModuleOver q A)) : IsLimitDiagram p := by
  have := innerFibration_forgetModule hq
  refine (isRelativeLimitDiagram_iff_isLimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀
    (pullback.snd _ _) p).1 (isRelativeLimitDiagram_of_isPullback (.of_hasPullback _ _) ?_)
  exact isRelativeLimitDiagram_forgetModule_of_isLimitDiagram hq hX _
    ((congrArg IsLimitDiagram (Category.assoc _ _ _)).mpr h)

/-- A diagram of modules over `A` has a limit if the underlying diagram of modules has a limit. The
limit is preserved by the passage to underlying modules. -/
theorem exists_isLimitDiagram_leftModulesOver (hq : IsCocartesianFibration q)
    (hX : IsInfinityOperad (q ≫ leftModuleOperad)) (d : K ⟶ LeftModulesOver q A)
    (hd : ∃ c : simplicialLeftCone K ⟶ ModuleFiber q,
      simplicialLeftConeDiagram.app K ≫ c = d ≫ underlyingModuleOver q A ∧ IsLimitDiagram c) :
    ∃ p : simplicialLeftCone K ⟶ LeftModulesOver q A, simplicialLeftConeDiagram.app K ≫ p = d ∧
      IsLimitDiagram p ∧ IsLimitDiagram (p ≫ underlyingModuleOver q A) := by
  obtain ⟨g, h₁, h₂, -, h₄⟩ := exists_isRelativeLimitDiagram_forgetModule hq hX
    (d ≫ pullback.fst _ _) (SSet.const A)
    (by rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const])
    (by simpa only [Category.assoc] using hd)
  let p : simplicialLeftCone K ⟶ LeftModulesOver q A :=
    pullback.lift g (stdSimplex.isTerminalObj₀.from _) (h₂.trans (SSet.comp_const _ _).symm)
  have hp : p ≫ pullback.fst _ _ = g := pullback.lift_fst _ _ _
  have hp' : IsLimitDiagram (p ≫ underlyingModuleOver q A) := by
    exact (congrArg IsLimitDiagram ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ underlyingModule q) hp))).mpr h₄
  refine ⟨p, pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _),
    isLimitDiagram_leftModulesOver_of_comp hq hX p hp', hp'⟩
  rw [Category.assoc, hp, h₁]

/-- Suppose that the underlying diagram of modules has a limit. Then a cone of modules over `A` is a
limit if and only if the underlying cone of modules is a limit. -/
theorem isLimitDiagram_leftModulesOver_iff (hq : IsCocartesianFibration q)
    (hX : IsInfinityOperad (q ≫ leftModuleOperad)) (p : simplicialLeftCone K ⟶ LeftModulesOver q A)
    (hp : ∃ c : simplicialLeftCone K ⟶ ModuleFiber q, simplicialLeftConeDiagram.app K ≫ c =
      (simplicialLeftConeDiagram.app K ≫ p) ≫ underlyingModuleOver q A ∧ IsLimitDiagram c) :
    IsLimitDiagram p ↔ IsLimitDiagram (p ≫ underlyingModuleOver q A) := by
  refine ⟨fun h ↦ ?_, isLimitDiagram_leftModulesOver_of_comp hq hX p⟩
  obtain ⟨p', h₁, h₂, h₃⟩ := exists_isLimitDiagram_leftModulesOver hq hX _ hp
  have := innerFibration_forgetModule hq
  have := quasicategory_moduleFiber hq
  have : (LeftModulesOver q A).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (forgetModule q) (SSet.const A))
  have key := HigherToposTheory.areHomotopic_of_isLimitDiagram_of_areHomotopic_base h₂ h
    (h₁ ▸ .refl _)
  exact (HigherToposTheory.isLimitDiagram_iff_of_areHomotopic (key.comp_right _)).1 h₃

/-- Let `F` be a map from modules over `A` to modules over `B` that is given by Cartesian lifts of
an edge from `B` to `A`. Then `F` does not change the underlying modules. -/
theorem areHomotopic_comp_underlyingModuleOver (hq : IsCocartesianFibration q)
    (hX : IsInfinityOperad (q ≫ leftModuleOperad)) (F : LeftModulesOver q A ⟶ LeftModulesOver q B)
    (H : LeftModulesOver q A ⊗ (Δ[1] : SSet.{u}) ⟶ LeftModules q)
    (h₀ : ι₀ ≫ H = F ≫ pullback.fst _ _) (h₁ : ι₁ ≫ H = pullback.fst _ _)
    (hH : ∀ m, IsCartesianEdge (forgetModule q) (lift (SSet.const m) (𝟙 _) ≫ H)) :
    AreHomotopic (F ≫ underlyingModuleOver q B) (underlyingModuleOver q A) := by
  have := quasicategory_moduleFiber hq
  let H' : SSet.Homotopy (F ≫ underlyingModuleOver q B) (underlyingModuleOver q A) :=
    ⟨H ≫ underlyingModule q, (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ underlyingModule q) h₀).trans (Category.assoc _ _ _)),
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ underlyingModule q) h₁),
      ((SSet.Subcomplex.isInitialBot).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _⟩
  refine HigherToposTheory.SliceClassification.areHomotopic_of_homotopy H' fun m ↦ ?_
  rw [← HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff,
    HigherToposTheory.SliceClassification.homEdge_yoneda]
  exact (congrArg IsEquivalenceEdge (Category.assoc _ _ _)).mp
    ((isCartesianEdge_forgetModule_iff hq hX _).1 (hH m))

/-- Restriction of scalars preserves limits of modules. -/
theorem isLimitDiagram_comp_of_isCartesianEdge (hq : IsCocartesianFibration q)
    (hX : IsInfinityOperad (q ≫ leftModuleOperad)) (F : LeftModulesOver q A ⟶ LeftModulesOver q B)
    (H : LeftModulesOver q A ⊗ (Δ[1] : SSet.{u}) ⟶ LeftModules q)
    (h₀ : ι₀ ≫ H = F ≫ pullback.fst _ _) (h₁ : ι₁ ≫ H = pullback.fst _ _)
    (hH : ∀ m, IsCartesianEdge (forgetModule q) (lift (SSet.const m) (𝟙 _) ≫ H))
    (p : simplicialLeftCone K ⟶ LeftModulesOver q A)
    (hp : ∃ c : simplicialLeftCone K ⟶ ModuleFiber q, simplicialLeftConeDiagram.app K ≫ c =
      (simplicialLeftConeDiagram.app K ≫ p) ≫ underlyingModuleOver q A ∧ IsLimitDiagram c)
    (h : IsLimitDiagram p) : IsLimitDiagram (p ≫ F) := by
  have := quasicategory_moduleFiber hq
  refine isLimitDiagram_leftModulesOver_of_comp hq hX _
    ((congrArg IsLimitDiagram (Category.assoc _ _ _)).mpr ?_)
  exact (HigherToposTheory.isLimitDiagram_iff_of_areHomotopic
    ((areHomotopic_comp_underlyingModuleOver hq hX F H h₀ h₁ hH).comp_left p)).2
      ((isLimitDiagram_leftModulesOver_iff hq hX p hp).1 h)

end HigherAlgebra
