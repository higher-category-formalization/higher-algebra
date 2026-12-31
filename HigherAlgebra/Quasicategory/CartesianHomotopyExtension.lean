module

public import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter1.IntervalEndomorphisms
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter3.MarkedFinalFiberExtension

/-!
# Natural transformations with Cartesian components

Let `p : X ⟶ S` be an inner fibration and `T` a set of edges of `S` that contains the degenerate
edges. Suppose that every edge in `T` that ends at the image of an object of `X` has a Cartesian
lift that ends at this object. Then every natural transformation in `S` with components in `T` that
ends at the image of a functor `f` lifts to a natural transformation with Cartesian components that
ends at `f`. The lift can be prescribed on a simplicial subset. The map `p` need not be a Cartesian
fibration.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (IsCartesianEdge)
open HigherToposTheory (MarkedSSet)
open HigherToposTheory.MarkedSSet (cofibrations flat flatHomEquiv markedAnodyne markedFinalVertex
  sharp)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S A B : SSet.{u}} {p : X ⟶ S}

/-- A homotopy with marked components, as a map of marked simplicial sets. -/
private def markedHomotopy (Y : MarkedSSet.{u}) (K : A ⊗ Δ[1] ⟶ Y.obj)
    (h : ∀ a : A _⦋0⦌, lift (SSet.const a) (𝟙 _) ≫ K ∈ Y.marked) :
    flat.obj A ⊗ sharp.obj (Δ[1] : SSet.{u}) ⟶ Y := ⟨K, fun {e} he ↦ by
  obtain ⟨⟨a, ha⟩, -⟩ := he
  have he : e = (e ≫ snd A (Δ[1] : SSet.{u})) ≫ lift (SSet.const a) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
      exact ha.symm
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
      rfl
  rcases HigherToposTheory.stdSimplex_one_edge_eq_id_or_const (e ≫ snd A (Δ[1] : SSet.{u}))
    with h' | ⟨v, h'⟩
  · rw [he, h', Category.id_comp]
    exact h a
  · rw [he, h', SSet.const_comp]
    exact (congrArg (· ∈ Y.marked) (SSet.const_comp _ K)).mpr (Y.const_mem _)⟩

/-- Let every edge in `T` that ends at the image of an object of `X` have a Cartesian lift with the
given target. Then natural transformations in `S` with components in `T` lift to natural
transformations with Cartesian components. The target of the lift is given, and the lift can be
prescribed on a simplicial subset. -/
theorem exists_extension_isCartesianEdge [S.Quasicategory] [InnerFibration p]
    {T : Set ((Δ[1] : SSet.{u}) ⟶ S)} (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T)
    (hp : ∀ (y : X _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ S), e ∈ T →
      stdSimplex.δ 0 ≫ e = SSet.const (p.app (op ⦋0⦌) y) →
        ∃ e' : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e' ∧ stdSimplex.δ 0 ≫ e' = SSet.const y ∧
          e' ≫ p = e)
    (j : A ⟶ B) [Mono j] (b : B ⊗ Δ[1] ⟶ S)
    (hb : ∀ v : B _⦋0⦌, lift (SSet.const v) (𝟙 _) ≫ b ∈ T) (f : B ⟶ X) (hf : f ≫ p = ι₁ ≫ b)
    (K : A ⊗ Δ[1] ⟶ X) (hK : K ≫ p = j ▷ _ ≫ b) (hKf : ι₁ ≫ K = j ≫ f)
    (hK' : ∀ a : A _⦋0⦌, IsCartesianEdge p (lift (SSet.const a) (𝟙 _) ≫ K)) :
    ∃ L : B ⊗ Δ[1] ⟶ X, L ≫ p = b ∧ ι₁ ≫ L = f ∧ j ▷ _ ≫ L = K ∧
      ∀ v : B _⦋0⦌, IsCartesianEdge p (lift (SSet.const v) (𝟙 _) ≫ L) := by
  let S' : MarkedSSet.{u} := ⟨S, T, hT⟩
  let X' : MarkedSSet.{u} := ⟨X, {e | e ≫ p ∈ T ∧ IsCartesianEdge p e}, fun x ↦
    ⟨by rw [SSet.const_comp]; exact hT _, HigherToposTheory.isPCartesianEdge_const p x⟩⟩
  let p' : X' ⟶ S' := ⟨p, fun h ↦ h.1⟩
  have hp' : markedAnodyne.rlp p' := by
    refine HigherToposTheory.MarkedSSet.CartesianConditions.rlp_markedAnodyne
      ⟨‹InnerFibration p›, fun e ↦ Iff.rfl, fun y e he h ↦ ?_⟩
    obtain ⟨y, rfl⟩ : ∃ y', y = SSet.const y' := ⟨_, (SSet.yonedaEquiv_symm_zero _).symm.trans
      (Equiv.symm_apply_apply SSet.yonedaEquiv y) |>.symm⟩
    obtain ⟨e', h₁, h₂, h₃⟩ := hp y e he (h.trans (SSet.const_comp _ _))
    exact ⟨e', ⟨h₃.symm ▸ he, h₁⟩, h₂, h₃⟩
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor MarkedSSet.{u}) (flat.map j)
    (markedFinalVertex 1)
  have hP : markedAnodyne P.ι :=
    (HigherToposTheory.MarkedSSet.markedAnodyne_pushoutProduct_iff P).1 <|
      HigherToposTheory.MarkedSSet.markedAnodyne_pushoutProduct_comm.1
        (HigherToposTheory.MarkedSSet.markedAnodyne_pushoutProduct
          (HigherToposTheory.MarkedSSet.markedAnodyne_markedFinalVertex 1)
          ((HigherToposTheory.MarkedSSet.cofibrations_iff _).2 ‹Mono j›))
  let t₁ : flat.obj B ⊗ flat.obj (Δ[0] : SSet.{u}) ⟶ X' :=
    fst _ _ ≫ (flatHomEquiv B X').symm f
  let t₂ : flat.obj A ⊗ sharp.obj (Δ[1] : SSet.{u}) ⟶ X' := markedHomotopy X' K fun a ↦ ⟨by
    have := hb (j.app (op ⦋0⦌) a)
    rwa [← SSet.const_comp, ← CartesianMonoidalCategory.lift_whiskerRight, Category.assoc, ← hK,
      ← Category.assoc] at this, hK' a⟩
  let b' : flat.obj B ⊗ sharp.obj (Δ[1] : SSet.{u}) ⟶ S' := markedHomotopy S' b hb
  have hv {C : SSet.{u}} : fst C (Δ[0] : SSet.{u}) ≫ ι₁ = C ◁ (markedFinalVertex.{u} 1).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, ι₁_fst, Category.comp_id, CartesianMonoidalCategory.whiskerLeft_fst]
    · rw [Category.assoc, ι₁_snd, SSet.comp_const, CartesianMonoidalCategory.whiskerLeft_snd]
      exact (SSet.comp_const _ _).symm
  have ht : (flat.map j ▷ flat.obj (Δ[0] : SSet.{u})) ≫ t₁ =
      (flat.obj A ◁ markedFinalVertex 1) ≫ t₂ := by
    apply HigherToposTheory.MarkedSSet.hom_ext
    change j ▷ _ ≫ fst _ _ ≫ f = A ◁ (markedFinalVertex.{u} 1).hom ≫ K
    rw [← hv, Category.assoc, hKf, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  have sq : CommSq (P.isPushout.desc t₁ t₂ ht) P.ι p' b' := by
    constructor
    apply P.hom_ext
    · rw [← Category.assoc, P.isPushout.inl_desc, ← Category.assoc, P.inl_ι]
      apply HigherToposTheory.MarkedSSet.hom_ext
      change (fst _ _ ≫ f) ≫ p = B ◁ (markedFinalVertex.{u} 1).hom ≫ b
      rw [← hv, Category.assoc, Category.assoc, hf]
    · rw [← Category.assoc, P.isPushout.inr_desc, ← Category.assoc, P.inr_ι]
      apply HigherToposTheory.MarkedSSet.hom_ext
      exact hK
  obtain ⟨⟨l, hl, hl'⟩⟩ := ((hp' _ hP).sq_hasLift sq).exists_lift
  have h₁ : (flat.obj B ◁ markedFinalVertex 1) ≫ l = t₁ := by
    change ((curriedTensor MarkedSSet.{u}).obj (flat.obj B)).map _ ≫ l = _
    rw [← P.inl_ι, Category.assoc, hl, P.isPushout.inl_desc]
  have h₂ : (flat.map j ▷ sharp.obj _) ≫ l = t₂ := by
    change ((curriedTensor MarkedSSet.{u}).map (flat.map j)).app _ ≫ l = _
    rw [← P.inr_ι, Category.assoc, hl, P.isPushout.inr_desc]
  refine ⟨l.hom, congrArg MarkedSSet.Hom.hom hl', ?_, congrArg MarkedSSet.Hom.hom h₂, fun v ↦ ?_⟩
  · replace h₁ : B ◁ (markedFinalVertex.{u} 1).hom ≫ l.hom = fst _ _ ≫ f :=
      congrArg MarkedSSet.Hom.hom h₁
    have h : fst B (Δ[0] : SSet.{u}) ≫ ι₁ ≫ l.hom = fst B (Δ[0] : SSet.{u}) ≫ f :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ l.hom) hv).trans h₁)
    replace h := congrArg (lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫ ·) h
    simpa only [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp] using h
  · exact (l.map_mem ((HigherToposTheory.MarkedSSet.mem_tensorObj_marked_iff _ _ _).2
      ⟨⟨v, (CartesianMonoidalCategory.lift_fst _ _).symm⟩, trivial⟩)).2

end HigherAlgebra.Quasicategory
