module

public import HigherAlgebra.Operad.InfinityOperad
public import LeanFormalizations.Quasicategories.FinalObjects
import HigherAlgebra.FinitePointed.Zero
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.RightMappingSpaceFinality
import LeanFormalizations.Quasicategories.WeakContractibility

/-!
# Final objects of ∞-operads

The two empty Segal conditions give existence and finality separately.
Uniqueness up to isomorphism in the homotopy category then forces the
image of every final vertex to be the singleton pointed set.
-/

open CategoryTheory Limits Opposite SSet
open HigherAlgebra HigherAlgebra.Quasicategory
open LeanFormalizations.Quasicategories (IsFinal rightMappingSpace rightMappingSpaceVertexEquiv
  isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map IsWeaklyContractible
  rightMappingSpace_kanComplex isFinal_iff_rlp_monomorphisms_rightMappingSpace
  isWeaklyContractible_iff_rlp_monomorphisms isIso_toKanHomotopyCategory_map_iff_of_kan)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}

/-- The empty family has a sum, even if there are no colors. -/
public theorem HasSegalObjects.exists_over_zero (h : HasSegalObjects p) :
    ∃ y, p.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 0) := by
  obtain ⟨y, _, hy, _⟩ := h (FinitePointed.obj 0)
    (fun i => Fin.elim0 i.down) (fun i => Fin.elim0 i.down)
  exact ⟨y, hy⟩

variable [X.Quasicategory]

/-- The empty Segal product is terminal. Every edge into the given vertex
lies over the same base arrow, so the entire right mapping space is weakly
contractible. No choice of inert lifts is required. -/
public theorem HasSegalMappingSpaces.isFinal_of_over_zero (h : HasSegalMappingSpaces p)
    {y : X _⦋0⦌} (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 0)) :
    IsFinal X y := by
  refine (isFinal_iff_rlp_monomorphisms_rightMappingSpace y).mpr fun x => ?_
  let M := nerveEquiv (p.app (op ⦋0⦌) x)
  have hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M := ComposableArrows.ext₀ rfl
  let f := FinitePointed.zero_isZero_obj.isTerminal.from M
  have htop : mappingSpaceOver p x y f = ⊤ := by
    apply top_unique
    intro n s _ i
    obtain ⟨g, hg⟩ := exists_edgeOver (rightMappingSpaceVertexEquiv x y
      ((rightMappingSpace x y).map i.op s)) hx hy
    rwa [FinitePointed.zero_isZero_obj.isTerminal.hom_ext g f] at hg
  let z : ULift.{u} (Fin (FinitePointed.obj.{u} 0).arity) → X _⦋0⦌ := fun i => Fin.elim0 i.down
  obtain ⟨φ, _, hφ⟩ := h M (FinitePointed.obj 0) f x y hx hy z
    (fun i => Fin.elim0 i.down) (fun i => Fin.elim0 i.down)
  let A := fun i => (mappingSpaceOver p x (z i) (f ≫ FinitePointed.ρ _ i) : SSet.{u})
  have : (∏ᶜ A).KanComplex := LeanFormalizations.Quasicategories.kanComplex_pi A
    (fun i => Fin.elim0 i.down)
  have : IsIso (terminal.from (∏ᶜ A)) := by
    refine ⟨⟨Pi.lift (fun i => Fin.elim0 i.down), ?_, terminal.hom_ext _ _⟩⟩
    exact Pi.hom_ext _ _ (fun i => Fin.elim0 i.down)
  have hA : IsWeaklyContractible (∏ᶜ A) := by
    unfold IsWeaklyContractible
    infer_instance
  have hc := (isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map φ
    ((isIso_toKanHomotopyCategory_map_iff_of_kan φ).mpr hφ)).mpr hA
  rw [htop] at hc
  have := rightMappingSpace_kanComplex x y
  apply (isWeaklyContractible_iff_rlp_monomorphisms _).mp
  exact (isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map
    (Subcomplex.topIso (rightMappingSpace x y)).hom (by infer_instance)).mp hc

/-- The final objects of an ∞-operad are exactly those over the zero arity,
and there is always at least one. -/
public theorem finalObjectsOfOperad (X : SSet.{u}) [X.Quasicategory]
    (p : X ⟶ FinitePointed.nerve.{u}) (h : IsInfinityOperad p) :
    (∀ x : X _⦋0⦌, IsFinal X x ↔ p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0)) ∧
      ∃ x : X _⦋0⦌, p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) ∧
        IsFinal X x := by
  obtain ⟨y, hy⟩ := h.2.2.exists_over_zero
  have hY := h.2.1.isFinal_of_over_zero hy
  refine ⟨fun x => ⟨fun hx => ?_, h.2.1.isFinal_of_over_zero⟩, y, hy, hY⟩
  obtain ⟨tx⟩ :=
    ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
  obtain ⟨ty⟩ :=
    ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal y).2 hY).isTerminal_homotopyCategory
  have e : HomotopyCategory.mk (p.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (p.app (op ⦋0⦌) y) :=
    (mapHomotopyCategory p).mapIso (tx.uniqueUpToIso ty)
  have z : IsFinal FinitePointed.nerve (p.app (op ⦋0⦌) y) := hy.symm ▸ FinitePointed.zero_isZero.2
  have q : IsFinal FinitePointed.nerve (p.app (op ⦋0⦌) x) :=
    (HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal _).1
      ((HigherToposTheory.SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e).2
        ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal _).2 z))
  let M := nerveEquiv (p.app (op ⦋0⦌) x)
  have eq : p.app (op ⦋0⦌) x = nerveEquiv.symm M := (nerveEquiv.symm_apply_apply _).symm
  rw [eq] at q ⊢
  obtain ⟨t⟩ := (HigherToposTheory.isFinal_nerve_iff_nonempty_isTerminal M).mp q
  -- At positive arity, the collapse and the identity would be distinct endomorphisms.
  have h0 : M.arity = 0 := by
    by_contra hne
    let i : ULift.{u} (Fin M.arity) := ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
    have hid := t.hom_ext (𝟙 M) (⟨fun _ => none, rfl⟩ : M ⟶ M)
    exact Option.some_ne_none i (congrArg (fun f : M ⟶ M => f.toFun (some i)) hid)
  exact congrArg (fun n => ComposableArrows.mk₀ (FinitePointed.obj.{u} n)) h0

end HigherAlgebra.Operad
