module

public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherToposTheory.Chapter5.PresentableFibrations
public import HigherToposTheory.Chapter6.CartesianSectionsTransport
import HigherToposTheory.Chapter3.LeftConeStrictificationModel

/-!
# Transport functors in a larger universe

We compare the coCartesian edges and the transport functors of a coCartesian fibration with those of
its lift to the next universe.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Quasicategory HigherToposTheory
open HigherToposTheory.CartesianSectionsTransport (strictFiberULiftIso strictFiberULiftIso_hom_fst)
open HigherToposTheory.PresentableFibrations (strictFiber)
open CartesianMonoidalCategory (fst snd lift lift_whiskerRight whiskerRight_snd_assoc)
open LeanFormalizations.Quasicategories (uliftStdIso)
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

noncomputable section

variable {X S : SSet.{u}}

/-- An edge is coCartesian if and only if its lift to the next universe is coCartesian. -/
theorem isCocartesianEdge_ulift_iff {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ X} :
    IsCocartesianEdge (SSet.uliftFunctor.{u + 1, u}.map q)
        ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u + 1, u}.map e) ↔
      IsCocartesianEdge q e := by
  have h : (stdSimplex.opIso.{u + 1} ⦋1⦌).inv ≫ opFunctor.map
      ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u + 1, u}.map e) =
        (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
        SSet.uliftFunctor.{u + 1, u}.map ((stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map e) := by
    ext d x
    rfl
  change IsCartesianEdge _ ((stdSimplex.opIso.{u + 1} ⦋1⦌).inv ≫ opFunctor.map
    ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u + 1, u}.map e)) ↔ _
  rw [h]
  change IsCartesianEdge (SSet.uliftFunctor.{u + 1, u}.map (opFunctor.map q)) _ ↔
    IsCartesianEdge (opFunctor.map q) _
  exact ⟨isCartesianEdge_of_uliftFunctor_map, isCartesianEdge_uliftFunctor_map⟩

private theorem ulift_yonedaEquiv_symm (x : X _⦋1⦌) :
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u + 1, u}.map (SSet.yonedaEquiv.symm x) =
      (SSet.yonedaEquiv (X := SSet.uliftFunctor.{u + 1, u}.obj X)).symm (ULift.up x) :=
  (Equiv.eq_symm_apply _).2 (congrArg ULift.up (Equiv.apply_symm_apply SSet.yonedaEquiv x))

private theorem strictFiberULiftIso_inv_fst (q : X ⟶ S) (s : S _⦋0⦌) :
    (strictFiberULiftIso q (ULift.up s)).inv ≫
        SSet.uliftFunctor.{u + 1, u}.map (pullback.fst q (SSet.const s)) =
      pullback.fst (SSet.uliftFunctor.{u + 1, u}.map q) (SSet.const (ULift.up s)) :=
  (Iso.inv_comp_eq _).2 (strictFiberULiftIso_hom_fst q (ULift.up s)).symm

/-- The lift of a transport functor is a transport functor of the lifted fibration. -/
theorem _root_.HigherAlgebra.Quasicategory.IsEdgeTransport.ulift {q : X ⟶ S} {s t : S _⦋0⦌}
    {g : Edge s t} {F : strictFiber q s ⟶ strictFiber q t} {H : strictFiber q s ⊗ Δ[1] ⟶ X}
    (hF : IsEdgeTransport q g F H)
    {g' : Edge (X := SSet.uliftFunctor.{u + 1, u}.obj S) (ULift.up s) (ULift.up t)}
    (hg : g'.edge = ULift.up g.edge) :
    ∃ H', IsEdgeTransport (SSet.uliftFunctor.{u + 1, u}.map q) g'
      ((strictFiberULiftIso q (ULift.up s)).inv ≫ SSet.uliftFunctor.{u + 1, u}.map F ≫
        (strictFiberULiftIso q (ULift.up t)).hom) H' := by
  let T : SSet.uliftFunctor.{u + 1, u}.obj (strictFiber q s) ⊗ Δ[1] ⟶
      SSet.uliftFunctor.{u + 1, u}.obj (strictFiber q s ⊗ Δ[1]) :=
    { app := fun n ↦ TypeCat.ofHom fun x ↦
        ULift.up (x.1.down, ((uliftStdIso.{u, u + 1} ⦋1⦌).inv.app n x.2).down)
      naturality := fun m n f ↦ rfl }
  have h₀ : ι₀ ≫ T = SSet.uliftFunctor.{u + 1, u}.map ι₀ := rfl
  have h₁ : ι₁ ≫ T = SSet.uliftFunctor.{u + 1, u}.map ι₁ := rfl
  refine ⟨(strictFiberULiftIso q (ULift.up s)).inv ▷ Δ[1] ≫ T ≫ SSet.uliftFunctor.{u + 1, u}.map H,
    ?_, ?_, ?_, fun c ↦ ?_⟩
  · change (strictFiberULiftIso q (ULift.up s)).inv ≫ (ι₀ ≫ T) ≫
      SSet.uliftFunctor.{u + 1, u}.map H = _
    rw [h₀, ← Functor.map_comp, hF.ι₀_comp, strictFiberULiftIso_inv_fst]
  · change (strictFiberULiftIso q (ULift.up s)).inv ≫ (ι₁ ≫ T) ≫
      SSet.uliftFunctor.{u + 1, u}.map H = _
    rw [h₁, ← Functor.map_comp, hF.ι₁_comp, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ _ ≫ ·) (strictFiberULiftIso_hom_fst q (ULift.up t)).symm
  · have h : T ≫ SSet.uliftFunctor.{u + 1, u}.map (snd _ _) =
        snd _ _ ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).inv := rfl
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, hF.comp_eq, Functor.map_comp,
      reassoc_of% h, ulift_yonedaEquiv_symm, hg, whiskerRight_snd_assoc]
  · let c' := ((strictFiberULiftIso q (ULift.up s)).inv.app (op ⦋0⦌) c).down
    have h : lift (SSet.const c) (𝟙 _) ≫ (strictFiberULiftIso q (ULift.up s)).inv ▷ Δ[1] ≫ T =
        (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
          SSet.uliftFunctor.{u + 1, u}.map (lift (SSet.const c') (𝟙 _)) := by
      rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
      rfl
    rw [reassoc_of% h, ← Functor.map_comp]
    exact isCocartesianEdge_ulift_iff.2 (hF.isCocartesianEdge c')

end

end HigherAlgebra.Fibrations
