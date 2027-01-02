module

public import HigherAlgebra.Operad.OperadFibration
import HigherAlgebra.Operad.NaturalPreoperad

/-!
# Base change of fibrations of ∞-operads

The base change of a fibration of ∞-operads along a map of ∞-operads is a fibration of ∞-operads,
and an edge of the fiber product is inert if and only if both projections are
(`isOperadFibration_of_isPullback`). For a base change along a map to `N(Fin∗)`, see
`IsInfinityOperad.of_isPullback_nerve`.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory Opposite
  SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-- The base change of an operad fibration `q : X ⟶ S` between ∞-operads along a map of ∞-operads
`b : O ⟶ S` is an operad fibration whose domain is an ∞-operad, and an edge in the pullback is
inert if and only if both of its projections are inert. -/
theorem isOperadFibration_of_isPullback {T X O S : SSet.{u}} [O.Quasicategory]
    [X.Quasicategory] [S.Quasicategory]
    {k : T ⟶ X} {t : T ⟶ O} {q : X ⟶ S} {b : O ⟶ S}
    {s : S ⟶ FinitePointed.nerve.{u}} (sq : IsPullback k t q b)
    (hS : IsInfinityOperad s) (hO : IsInfinityOperad (b ≫ s)) (hb : IsOperadMap (b ≫ s) s b)
    (hX : IsInfinityOperad (q ≫ s)) (hq : IsOperadFibration (q ≫ s) s q) :
    ∃ _ : T.Quasicategory, IsInfinityOperad (t ≫ b ≫ s) ∧
      IsOperadFibration (t ≫ b ≫ s) (b ≫ s) t ∧
      ∀ e, IsInertEdge (t ≫ b ≫ s) e ↔
        IsInertEdge (q ≫ s) (e ≫ k) ∧ IsInertEdge (b ≫ s) (e ≫ t) := by
  let P := naturalPreoperad (q ≫ s)
  let R := naturalPreoperad (b ≫ s)
  let B' := naturalPreoperad s
  let W : MarkedOver inertEdges.{u} :=
    ⟨MarkedSSetOver.mk
      { obj := T
        marked := {e | e ≫ k ∈ P.obj.left.marked ∧ e ≫ t ∈ R.obj.left.marked}
        const_mem := fun x ↦ ⟨SSet.const_comp x k ▸ MarkedSSet.const_mem _ _,
          SSet.const_comp x t ▸ MarkedSSet.const_mem _ _⟩ } (t ≫ b ≫ s),
      fun e he ↦ (congrArg (· ∈ inertEdges.{u}) (Category.assoc e t (b ≫ s))).mp
        (R.property _ he.2)⟩
  let F : W ⟶ R := ObjectProperty.homMk (Over.homMk ⟨t, fun he ↦ he.2⟩ (MarkedSSet.hom_ext rfl))
  let G : W ⟶ P := ObjectProperty.homMk (Over.homMk ⟨k, fun he ↦ he.1⟩
    (MarkedSSet.hom_ext (show k ≫ (q ≫ s) = t ≫ b ≫ s by
      rw [← Category.assoc, sq.w, Category.assoc])))
  let qM : P ⟶ B' := naturalPreoperadMap hq.1
  let bM : R ⟶ B' := naturalPreoperadMap hb
  have hsqM : G ≫ qM = F ≫ bM := MarkedOver.hom_ext sq.w
  obtain ⟨M, -, -, -, -, -, -, hF⟩ := exists_modelCategory.{u}
  let := M
  have hqM_fib : Fibration qM :=
    (hF qM (isMarkedOperad_naturalPreoperad hS)).2
      ⟨isMarkedOperad_naturalPreoperad hX, hq.2⟩
  have hF_fib : Fibration F := by
    rw [fibration_iff, ← trivialCofibrations_rlp] at hqM_fib ⊢
    intro A B i hi
    have : HasLiftingProperty i qM := hqM_fib i hi
    refine ⟨fun {a b'} sq' ↦ ?_⟩
    have sP : CommSq (a ≫ G) i qM (b' ≫ bM) :=
      ⟨by rw [Category.assoc, hsqM, ← Category.assoc, sq'.w, Category.assoc]⟩
    have w : sP.lift.hom.left.hom ≫ q = b'.hom.left.hom ≫ b :=
      congrArg (fun m : B ⟶ B' ↦ m.hom.left.hom) sP.fac_right
    let l : B ⟶ W := ObjectProperty.homMk (Over.homMk
      ⟨sq.lift _ _ w, fun {e} he ↦
        ⟨(congrArg (· ∈ P.obj.left.marked) ((Category.assoc _ _ _).trans
            (congrArg (e ≫ ·) (sq.lift_fst _ _ w)))).mpr (sP.lift.hom.left.map_mem he),
          (congrArg (· ∈ R.obj.left.marked) ((Category.assoc _ _ _).trans
            (congrArg (e ≫ ·) (sq.lift_snd _ _ w)))).mpr (b'.hom.left.map_mem he)⟩⟩
      (MarkedSSet.hom_ext ((sq.lift_snd_assoc _ _ w _).trans
        (congrArg MarkedSSet.Hom.hom (Over.w b'.hom)))))
    refine ⟨⟨⟨l, ?_, MarkedOver.hom_ext (sq.lift_snd _ _ w)⟩⟩⟩
    refine MarkedOver.hom_ext (sq.hom_ext ?_ ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sq.lift_fst _ _ w)).trans ?_)
      exact congrArg (·.hom.left.hom) sP.fac_left
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sq.lift_snd _ _ w)).trans ?_)
      exact congrArg (·.hom.left.hom) sq'.w.symm
  obtain ⟨⟨_, h₁, h₂⟩, h₃⟩ := (hF F (isMarkedOperad_naturalPreoperad hO)).1 hF_fib
  have h₄ (e) : IsInertEdge (t ≫ b ≫ s) e ↔
      IsInertEdge (q ≫ s) (e ≫ k) ∧ IsInertEdge (b ≫ s) (e ≫ t) := by
    refine (Set.ext_iff.1 h₂ e).symm.trans (and_congr ?_ ?_)
    · exact Set.ext_iff.1 (marked_naturalPreoperad (q ≫ s)) _
    · exact Set.ext_iff.1 (marked_naturalPreoperad (b ≫ s)) _
  exact ⟨‹_›, h₁, ⟨⟨rfl, fun e he ↦ ((h₄ e).1 he).2⟩, h₃⟩, h₄⟩

end HigherAlgebra.Operad
