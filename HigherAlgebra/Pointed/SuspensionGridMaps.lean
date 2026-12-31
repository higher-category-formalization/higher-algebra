module

public import HigherAlgebra.Nerve.DiagramArrows
public import HigherAlgebra.Nerve.SmallNerveProducts
public import HigherAlgebra.Pointed.SuspensionFunctor
import HigherAlgebra.Limits.KanExtensionTransformations
import HigherAlgebra.Nerve.FacePositions
import HigherAlgebra.Pointed.DistinguishedTriangles

/-!
# Maps between suspension grids

Let `s` be a functorial choice of suspension squares. We consider diagrams `H` on the pairs `(i, j)`
with `0 ≤ i, j ≤ n` that are a zero object at `(i, j)` for `i ≠ j`, and whose squares on `k, k + 1`
are the chosen squares (`IsSectionGrid s H`). Then `H (n, n)` is the `n`-fold suspension of
`H (0, 0)`.

* `IsSuspensionSection.exists_isSectionGrid` : there is such a grid with a given value at `(0, 0)`.
* `IsSectionGrid.exists_homotopy` : every morphism `φ : H (0, 0) ⟶ H' (0, 0)` in the homotopy
  category extends to a transformation from `H` to `H'`, and the component of this transformation at
  `(n, n)` is the `n`-fold suspension of `φ`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Quasicategories
open HigherAlgebra.SimplexCategory (IsInitialPair isPointwiseLeftKan_isInitialPair)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.SliceClassification (homotopyPrecomp)
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Pointed

/-- The powers of an endofunctor, where `T ^ (n + 1)` is `T ^ n` followed by `T`. The functor
`Homology.endofunctorPow` has `T` as the first factor instead. The two are isomorphic, but not equal
by definition. -/
@[expose] def functorPower {E : Type*} [Category* E] (T : E ⥤ E) (n : ℕ) : E ⥤ E :=
  Nat.rec (motive := fun _ ↦ E ⥤ E) (𝟭 E) (fun _ H ↦ H ⋙ T) n

variable {C : SSet.{u}} {n : ℕ} {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
  {H H' : smallNerve.{u} (Fin (n + 1) × Fin (n + 1)) ⟶ C}

/-- A diagram on the pairs `(i, j)` that is zero for `i ≠ j`, and whose squares on the vertices
`k, k + 1` in both directions are the suspension squares given by `s`. -/
structure IsSectionGrid (s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (H : smallNerve.{u} (Fin (n + 1) × Fin (n + 1)) ⟶ C) : Prop where
  intro ::
  isZero (i j : Fin (n + 1)) : i ≠ j →
    IsZero C (H.app _ (nerveEquiv.symm (AsSmall.up.obj (i, j))))
  square_eq (k : Fin n) : squareIso.hom ≫ smallNerveMap ((step k).prod (step k)) ≫ H =
    (functionSpaceVertexEquiv _ C).symm
      (s.app _ (H.app _ (nerveEquiv.symm (AsSmall.up.obj (k.castSucc, k.castSucc)))))

namespace IsSectionGrid

/-- The square on the vertices `k, k + 1` is a pushout square. -/
theorem isPushoutSquare (hs : IsSuspensionSection s) (hH : IsSectionGrid s H) (k : Fin n) :
    IsPushoutSquare (squareIso.hom ≫ smallNerveMap ((step k).prod (step k)) ≫ H) :=
  hH.square_eq k ▸ ((isSuspensionSection_iff.1 hs).2 _).2.2

private theorem app_squareIso (k : Fin n) (e : Fin 2) :
    (squareIso.{u}.hom ≫ smallNerveMap ((step k).prod (step k))).app (op ⦋0⦌)
      (squareShapeVertex e e) =
        nerveEquiv.symm (AsSmall.up.obj ((step k).obj e, (step k).obj e)) := by
  fin_cases e <;> exact ComposableArrows.ext₀ rfl

variable [C.Quasicategory]

omit [C.Quasicategory] in
/-- The value of a grid at `(k + 1, k + 1)` is the suspension of its value at `(k, k)`. -/
theorem app_succ (hH : IsSectionGrid s H) (k : Fin n) :
    H.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (k.succ, k.succ))) = (suspension s).app _
      (H.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (k.castSucc, k.castSucc)))) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hH.square_eq k) (op ⦋0⦌))
    (squareShapeVertex 1 1)
  refine Eq.trans ?_ (h.trans ?_)
  · exact (congrArg (H.app (op ⦋0⦌)) (app_squareIso k 1)).symm
  · exact (evalAtVertex_app_functionSpaceVertexEquiv _ _).symm.trans
      (congrArg _ (Equiv.apply_symm_apply _ _))

omit [C.Quasicategory] in
/-- The value of a grid at `(n, n)` is the `n`-fold suspension of its value at `(0, 0)`. -/
theorem mk_app_diagonal (hH : IsSectionGrid s H) (m : ℕ) (hm : m < n + 1) :
    mk (H.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (⟨m, hm⟩, ⟨m, hm⟩)))) =
      (functorPower (mapHomotopyCategory (suspension s)) m).obj
        (mk (H.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (0, 0))))) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (congrArg mk (hH.app_succ ⟨m, by lia⟩)).trans
      (congrArg (mapHomotopyCategory (suspension s)).obj (ih (by lia)))

/-- The component at `(k + 1, k + 1)` is the suspension of the component at `(k, k)`. -/
private theorem isComponent_succ (hs : IsSuspensionSection s) (hH : IsSectionGrid s H)
    (hH' : IsSectionGrid s H') (γ : SSet.Homotopy H H') (k : Fin n) {X X' : C _⦋0⦌}
    {φ : mk X ⟶ mk X'} (hφ : IsComponent γ (AsSmall.up.obj (k.castSucc, k.castSucc)) φ) :
    IsComponent γ (AsSmall.up.obj (k.succ, k.succ))
      (X := (suspension s).app _ X) (Y := (suspension s).app _ X')
      ((mapHomotopyCategory (suspension s)).map φ :) := by
  obtain ⟨rfl, rfl⟩ := hφ.ends_eq
  let N : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
    (squareIso.hom ≫ smallNerveMap ((step k).prod (step k))) ▷ Δ[1] ≫ γ.h
  have hN (e : Fin 2) : lift (SSet.const (squareShapeVertex e e)) (𝟙 Δ[1]) ≫ N =
      lift (SSet.const (nerveEquiv.symm (AsSmall.up.obj ((step k).obj e, (step k).obj e))))
        (𝟙 Δ[1]) ≫ γ.h := by
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp,
      app_squareIso]
  have h₀ : SSet.ι₀ ≫ N = (functionSpaceVertexEquiv _ C).symm (s.app _ (H.app _ _)) :=
    (ι₀_comp_assoc _ _).trans ((congrArg (_ ≫ ·) γ.h₀).trans
      ((Category.assoc _ _ _).trans (hH.square_eq k)))
  have h₁ : SSet.ι₁ ≫ N = (functionSpaceVertexEquiv _ C).symm (s.app _ (H'.app _ _)) :=
    (ι₁_comp_assoc _ _).trans ((congrArg (_ ≫ ·) γ.h₁).trans
      ((Category.assoc _ _ _).trans (hH'.square_eq k)))
  have hψ := isComponent_app γ (AsSmall.up.obj (k.succ, k.succ))
  have h := hasSquareMap_iff_exists_represents.2 ⟨N, h₀, h₁,
    (congrArg (Represents · φ) (hN 0)).mpr hφ, (congrArg (Represents · _) (hN 1)).mpr hψ⟩
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  have key {Z Z' : C _⦋0⦌} {ψ : mk Z ⟶ mk Z'}
      (hψ : IsComponent γ (AsSmall.up.obj (k.succ, k.succ)) ψ) (h : HasSquareMap
        (s.app _ (H.app _ (nerveEquiv.symm (AsSmall.up.obj (k.castSucc, k.castSucc)))))
        (s.app _ (H'.app _ (nerveEquiv.symm (AsSmall.up.obj (k.castSucc, k.castSucc))))) φ ψ) :
      IsComponent γ (AsSmall.up.obj (k.succ, k.succ))
        ((mapHomotopyCategory (suspension s)).map φ :) := by
    obtain ⟨rfl, rfl⟩ := hψ.ends_eq
    have e := hH.app_succ k
    have e' := hH'.app_succ k
    revert ψ
    rw [e, e']
    intro ψ hψ h
    exact ((hs.isSuspensionSquare _).existsUnique (hs.isSuspensionSquare _).toIsZeroSquare φ).unique
      h (hs.hasSquareMap φ) ▸ hψ
  exact key hψ h

private theorem exists_isComponent_diagonal (hs : IsSuspensionSection s) (hH : IsSectionGrid s H)
    (hH' : IsSectionGrid s H') {γ : SSet.Homotopy H H'} {X X' : C _⦋0⦌} {φ : mk X ⟶ mk X'}
    (hφ : IsComponent γ (AsSmall.up.obj (0, 0)) φ) (m : ℕ) (hm : m < n + 1) :
    ∃ (Y Y' : C _⦋0⦌) (f : mk Y ⟶ mk Y')
      (h : mk Y = (functorPower (mapHomotopyCategory (suspension s)) m).obj (mk X))
      (h' : mk Y' = (functorPower (mapHomotopyCategory (suspension s)) m).obj (mk X')),
      IsComponent γ (AsSmall.up.obj (⟨m, hm⟩, ⟨m, hm⟩)) f ∧ f ≫ eqToHom h' = eqToHom h ≫
        (functorPower (mapHomotopyCategory (suspension s)) m).map φ := by
  induction m with
  | zero => exact ⟨X, X', φ, rfl, rfl, hφ, (Category.comp_id _).trans (Category.id_comp _).symm⟩
  | succ m ih =>
    obtain ⟨Y, Y', f, h, h', hf, e⟩ := ih (by lia)
    refine ⟨_, _, _, congrArg (mapHomotopyCategory (suspension s)).obj h,
      congrArg (mapHomotopyCategory (suspension s)).obj h',
      isComponent_succ hs hH hH' γ ⟨m, by lia⟩ hf, ?_⟩
    have e' := congrArg (mapHomotopyCategory (suspension s)).map e
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map,
      eqToHom_map] at e'
    exact e'

/-- Every morphism between the values at `(0, 0)` extends to a transformation of grids. The
component of the transformation at `(n, n)` is the `n`-fold suspension of the morphism. -/
theorem exists_homotopy (hs : IsSuspensionSection s) (hH : IsSectionGrid s H)
    (hH' : IsSectionGrid s H') {X X' : C _⦋0⦌}
    (hX : H.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (0, 0))) = X)
    (hX' : H'.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (0, 0))) = X') (φ : mk X ⟶ mk X') :
    ∃ γ : SSet.Homotopy H H', IsComponent γ (AsSmall.up.obj (0, 0)) φ ∧
      ∀ {Y Y' : C _⦋0⦌} (f : mk Y ⟶ mk Y')
        (h : mk Y = (functorPower (mapHomotopyCategory (suspension s)) n).obj (mk X))
        (h' : mk Y' = (functorPower (mapHomotopyCategory (suspension s)) n).obj (mk X')),
        IsComponent γ (AsSmall.up.obj (Fin.last n, Fin.last n)) f →
          f ≫ eqToHom h' = eqToHom h ≫
            (functorPower (mapHomotopyCategory (suspension s)) n).map φ := by
  have h₁ (b : AsSmall.{u} (IsInitialPair n).FullSubcategory)
      (f : b ⟶ AsSmall.up.obj ⟨(0, 0), Or.inr rfl⟩) : b = AsSmall.up.obj ⟨(0, 0), Or.inr rfl⟩ :=
    ULift.ext (ObjectProperty.FullSubcategory.ext (_root_.Prod.ext
      (Fin.le_zero_iff.1 (leOfHom (ULift.down f).hom.1))
      (Fin.le_zero_iff.1 (leOfHom (ULift.down f).hom.2))))
  have h₂ (b : AsSmall.{u} (IsInitialPair n).FullSubcategory)
      (hb : b ≠ AsSmall.up.obj ⟨(0, 0), Or.inr rfl⟩) :
      (ULift.down b).obj.1 ≠ (ULift.down b).obj.2 := fun h ↦ by
    have h' := (ULift.down b).property.resolve_left (not_not.2 h)
    exact hb (ULift.ext (ObjectProperty.FullSubcategory.ext (_root_.Prod.ext h' (h ▸ h'))))
  obtain ⟨γ, hγ⟩ := exists_homotopy_isComponent
    (isFullInclusion_smallFunctor (j := (IsInitialPair n).ι) (P := IsInitialPair n)
      (fun _ _ h ↦ ObjectProperty.FullSubcategory.ext h)
      fun d ↦ ⟨fun h ↦ ⟨⟨d, h⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.property⟩)
    (isPointwiseLeftKan_isInitialPair (hH.isPushoutSquare hs)) (G := H') h₁
    ⟨fun f g ↦ ULift.ext (ObjectProperty.hom_ext _ (_root_.Prod.ext (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)))⟩ (fun b hb ↦ (hH'.isZero _ _ (h₂ b hb)).2) hX hX' φ
  refine ⟨γ, hγ, fun {Z Z'} f h h' hf ↦ ?_⟩
  obtain ⟨Y, Y', f', k, k', hf', e⟩ := exists_isComponent_diagonal hs hH hH' hγ n n.lt_succ_self
  obtain ⟨rfl, rfl⟩ := hf.ends_eq
  obtain ⟨rfl, rfl⟩ := hf'.ends_eq
  exact hf.unique hf' ▸ e

end IsSectionGrid

/-- Every object `X` is the value at `(0, 0)` of a grid. -/
theorem IsSuspensionSection.exists_isSectionGrid (hs : IsSuspensionSection s) (X : C _⦋0⦌) (n : ℕ) :
    ∃ H : smallNerve.{u} (Fin (n + 1) × Fin (n + 1)) ⟶ C, IsSectionGrid s H ∧
      H.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (0, 0))) = X := by
  obtain ⟨H, hH, h, h₀, -⟩ := hs.exists_isSuspensionGrid X n
  have key (p) := congrArg (H.app (op ⦋0⦌)) (gridIso_inv_app.{u} (n := n) p)
  refine ⟨(gridIso n).inv ≫ H, ⟨fun i j hij ↦ ?_, fun k ↦ ?_⟩, (key _).trans h₀⟩
  · exact (key (i, j)).symm ▸ hH.isZero i j hij
  · refine Eq.trans ?_ ((h k).trans (congrArg (fun x ↦ (functionSpaceVertexEquiv _ C).symm
      (s.app _ x)) (key (k.castSucc, k.castSucc)).symm))
    rw [← Category.assoc, ← map_mkOfSucc_gridIso, Category.assoc, Iso.hom_inv_id_assoc]

end HigherAlgebra.Pointed
