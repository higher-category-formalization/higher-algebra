module

public import HigherAlgebra.DGCategory.Nerve.Functor
public import HigherAlgebra.DGCategory.Nerve.HomotopyCategory
public import HigherAlgebra.DGCategory.QuasiEquivalence
public import HigherToposTheory.Chapter2.JoyalModelCategory

import HigherAlgebra.DGCategory.Nerve.Adjunction
import HigherAlgebra.DGCategory.Nerve.Lifting
import HigherAlgebra.DGCategory.Nerve.Quasicategory
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# The differential graded nerve is a right Quillen functor

An edge of the differential graded nerve is an equivalence if and only if its cycle is a homotopy
equivalence. So the nerve of a fibration of differential graded categories lifts equivalences with
given source. It is also an inner fibration, and therefore a fibration in the Joyal model
structure. The nerve of a trivial fibration is a trivial fibration. For small differential graded
categories the nerve has a left adjoint, so it is a right Quillen functor.
-/

public section

open CategoryTheory HomotopicalAlgebra
open scoped Simplicial

universe w v u

namespace HigherAlgebra

namespace DGCategory.NerveModel

variable {k : Type u} [CommRing k] {C : Type w} {D : DGCategory.{w, v} k C} {M : D.NerveModel}

/-- An edge of the nerve is an equivalence if and only if its cycle is a homotopy equivalence. -/
theorem nonempty_invStruct_iff {s t : M.toSSet _⦋0⦌} (E : M.toSSet.Edge s t) {X Y : C}
    {f : (D.Map X Y).X 0} (h : M.edge E.edge = ⟨X, Y, f⟩) :
    Nonempty E.InvStruct ↔ IsHomotopyEquivalence f := by
  rw [isHomotopyEquivalence_iff]
  obtain ⟨rfl, rfl⟩ := vertex_of_edge_eq E h
  obtain rfl : (cycle E).1 = f := by simpa using (edge_eq_cycle E).symm.trans h
  constructor
  · rintro ⟨E', T, T'⟩
    refine ⟨(cycle E).2, (cycle E').1, (cycle E').2, ?_, ?_⟩
    · exact (homotopyClass_eq_iff _ _).1 ((homotopyClass_cycle_comp T).trans
        (congrArg homotopyClass (cycle_id s)))
    · exact (homotopyClass_eq_iff _ _).1 ((homotopyClass_cycle_comp T').trans
        (congrArg homotopyClass (cycle_id t)))
  · rintro ⟨hf, g, hg, ⟨z, hz⟩, z', hz'⟩
    obtain ⟨e, he⟩ := (M.exists_edge_eq_iff _ _ g).2 hg
    obtain ⟨h₁, h₂⟩ := M.vertex_δ_of_edge_eq _ _ _ _ he
    let E' : M.toSSet.Edge t s := .mk e (M.vertex_bijective.1 h₁) (M.vertex_bijective.1 h₂)
    have hid (s : M.toSSet _⦋0⦌) : M.edge (SSet.Edge.id s).edge = ⟨_, _, D.one (M.vertex s)⟩ :=
      M.edge_σ s
    obtain ⟨T, hT⟩ := (M.exists_triangle_eq_iff _ _ _ _ g _ z).2 ⟨hf, hg, D.d_one _, hz⟩
    obtain ⟨T', hT'⟩ := (M.exists_triangle_eq_iff _ _ _ g _ _ z').2 ⟨hg, hf, D.d_one _, hz'⟩
    obtain ⟨a₁, a₂, a₃⟩ := M.edge_δ_of_triangle_eq _ _ _ _ _ _ _ _ hT
    obtain ⟨b₁, b₂, b₃⟩ := M.edge_δ_of_triangle_eq _ _ _ _ _ _ _ _ hT'
    exact ⟨E',
      .mk T (M.edge_injective (a₁.trans h.symm)) (M.edge_injective (a₂.trans he.symm))
        (M.edge_injective (a₃.trans (hid s).symm)),
      .mk T' (M.edge_injective (b₁.trans he.symm)) (M.edge_injective (b₂.trans h.symm))
        (M.edge_injective (b₃.trans (hid t).symm))⟩

end DGCategory.NerveModel

namespace DGCat

open DGCategory

variable {k : Type u} [CommRing k] {D E : DGCat.{w, v} k} {F : D ⟶ E}

/-- The nerve of a fibration of differential graded categories is a categorical fibration. -/
theorem categoricalFibrations_nerveFunctor_map (hF : fibrations k F) :
    SSet.categoricalFibrations ((nerveFunctor k).map F) := by
  have : ((nerveFunctor k).obj E).Quasicategory := E.str.quasicategory_nerve
  rw [SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges]
  refine ⟨⟨?_⟩, fun a e hae he => ?_⟩
  · rintro _ _ _ ⟨i, h₀, h₁⟩
    exact hasLiftingProperty_horn_nerveFunctor_map hF.1 h₀ h₁
  let s : E.str.nerveModel.toSSet _⦋1⦌ := SSet.yonedaEquiv e
  let X := D.str.nerveModel.vertex (SSet.yonedaEquiv a)
  obtain ⟨Z, Y, b, hs⟩ : ∃ Z Y b, E.str.nerveModel.edge s = ⟨Z, Y, b⟩ := ⟨_, _, _, rfl⟩
  have hb : IsHomotopyEquivalence b :=
    (DGCategory.NerveModel.nonempty_invStruct_iff (M := E.str.nerveModel) (.mk' s) hs).1 he
  obtain rfl : DGFunctor.obj F X = Z := by
    refine Eq.trans ?_ (E.str.nerveModel.vertex_δ_of_edge_eq _ _ _ _ hs).1
    have h := (congrArg SSet.yonedaEquiv hae).trans (SSet.stdSimplex.yonedaEquiv_δ_comp e 1)
    exact congrArg E.str.nerveModel.vertex h
  obtain ⟨Y', f, hf, h⟩ := hF.2 X Y b hb
  obtain ⟨l, hl⟩ := (D.str.nerveModel.exists_edge_eq_iff _ _ f).2 (hf.1 (-1))
  obtain ⟨σ, rfl⟩ : ∃ σ : (Δ[1] : SSet.{max w v}) ⟶ (nerveFunctor k).obj D,
    SSet.yonedaEquiv σ = l := SSet.yonedaEquiv.surjective l
  refine ⟨σ, SSet.yonedaEquiv.injective (D.str.nerveModel.vertex_bijective.1 ?_),
    SSet.yonedaEquiv.injective (E.str.nerveModel.edge_injective (Eq.trans ?_ hs.symm)),
    (DGCategory.NerveModel.nonempty_invStruct_iff (M := D.str.nerveModel) (.mk' _) hl).2 hf⟩
  · exact (congrArg D.str.nerveModel.vertex (SSet.stdSimplex.yonedaEquiv_δ_comp σ 1)).trans
      (D.str.nerveModel.vertex_δ_of_edge_eq _ _ _ _ hl).1
  · have h' := congrArg (fun p : Σ X Y, (D.str.Map X Y).X 0 =>
      (⟨DGFunctor.obj F p.1, DGFunctor.obj F p.2.1, DGFunctor.mapHom F p.2.2⟩ :
        Σ X Y, (E.str.Map X Y).X 0)) hl
    exact h'.trans (congrArg (Sigma.mk (DGFunctor.obj F X)) h)

/-- The nerve of a fibration of differential graded categories is a fibration in the Joyal model
structure. -/
theorem fibration_nerveFunctor_map (hF : fibrations k F) :
    letI := HigherToposTheory.joyalModelCategory.{max w v}
    Fibration ((nerveFunctor k).map F) := by
  let := HigherToposTheory.joyalModelCategory.{max w v}
  rw [fibration_iff, HigherToposTheory.joyalModelCategory_classes.2.2]
  exact categoricalFibrations_nerveFunctor_map hF

/-- The nerve of a trivial fibration of differential graded categories is a weak equivalence in the
Joyal model structure. -/
theorem weakEquivalence_nerveFunctor_map (hF : fibrations k F) (hF' : quasiEquivalences k F) :
    letI := HigherToposTheory.joyalModelCategory.{max w v}
    WeakEquivalence ((nerveFunctor k).map F) := by
  let := HigherToposTheory.joyalModelCategory.{max w v}
  rw [weakEquivalence_iff, HigherToposTheory.joyalModelCategory_classes.2.1]
  have h := (DGFunctor.isFibration_and_isQuasiEquivalence_iff F).1 ⟨hF, hF'⟩
  refine (SSet.categoricalFibrations_inf_categoricalEquivalences.{max w v}.ge _ ?_).2
  exact rlp_monomorphisms_nerveFunctor_map h.1 hF.1 hF'.1

/-- The differential graded nerve of small differential graded categories is a right Quillen functor
to the Joyal model structure. It has a left adjoint and preserves fibrations and trivial
fibrations. -/
theorem nerveFunctor_isRightQuillen (k : Type u) [CommRing k] :
    letI := HigherToposTheory.joyalModelCategory.{u}
    (nerveFunctor.{u, u} k).IsRightAdjoint ∧
      (∀ ⦃D E : DGCat.{u, u} k⦄ (F : D ⟶ E), fibrations k F → Fibration ((nerveFunctor k).map F)) ∧
      ∀ ⦃D E : DGCat.{u, u} k⦄ (F : D ⟶ E), fibrations k F → quasiEquivalences k F →
        Fibration ((nerveFunctor k).map F) ∧ WeakEquivalence ((nerveFunctor k).map F) :=
  ⟨isRightAdjoint_nerveFunctor, fun _ _ _ hF => fibration_nerveFunctor_map hF,
    fun _ _ _ hF hF' => ⟨fibration_nerveFunctor_map hF, weakEquivalence_nerveFunctor_map hF hF'⟩⟩

end DGCat

end HigherAlgebra
