module

public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherAlgebra.Quasicategory.MapsOverFamilies

/-!
# Composition of maps over a base with a trivial Kan fibration

Let `b : P ⟶ B` and `r : X ⟶ B` be maps of simplicial sets. Composition with a map `g : E ⟶ X` goes
from the maps `P ⟶ E` over `B` to the maps `P ⟶ X` over `B`.

- `trivialKanFibrations_mapsOverSubcomplex`: if `g` is a trivial Kan fibration, then so is the
  composition with `g`, also for full simplicial subsets that correspond to each other.
- `isClosedUnderIsomorphisms_mapsOver_comp`: a property of maps `P ⟶ X` that is invariant under
  equivalence gives such a property of maps `P ⟶ E`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory (overMappingSpace overMappingSpaceVertexEquiv trivialKanFibrations
  trivialKanFibrations_eq_rlp_monomorphisms)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {P E X B S : SSet.{u}} {b : P ⟶ B} {r : X ⟶ B} {g : E ⟶ X}

/-- Composition with a trivial Kan fibration `g` is a trivial Kan fibration between simplicial sets
of maps over a base. -/
theorem trivialKanFibrations_mapsOverSubcomplex (hg : trivialKanFibrations g) {p : E ⟶ B}
    (hp : g ≫ r = p) {b' : P ⟶ B} (hb : b = b') {Q : (P ⟶ E) → Prop} {Q' : (P ⟶ X) → Prop}
    {π : (mapsOverSubcomplex b' p Q : SSet.{u}) ⟶ (mapsOverSubcomplex b r Q' : SSet.{u})}
    (hπ : π ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (ihom P).map g)
    (hQ : ∀ F, F ≫ p = b' → Q' (F ≫ g) → Q F) : trivialKanFibrations π := by
  subst hp hb
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hg ⊢
  intro A C j hj
  have : Mono j := hj
  refine ⟨fun {u v} sq ↦ ?_⟩
  have ex {C : SSet.{u}} {Z : SSet.{u}} (f : C ⟶ (ihom P).obj Z) : ∃ F, curry F = f :=
    ⟨uncurry f, curry_uncurry f⟩
  obtain ⟨U, hU⟩ := ex (u ≫ mapsOverInclusion _ _ _)
  obtain ⟨V, hV⟩ := ex (v ≫ mapsOverInclusion _ _ _)
  have w : U ≫ g = P ◁ j ≫ V := by
    apply curry_injective
    rw [curry_natural_right, hU, curry_natural_left, hV, Category.assoc, ← hπ, sq.w_assoc]
  obtain ⟨⟨l, h₁, h₂⟩⟩ :=
    (hg (P ◁ j) (inferInstanceAs (Mono ((tensorLeft P).map j)))).sq_hasLift ⟨w⟩
  obtain ⟨hV₁, hV₂⟩ := (exists_comp_mapsOverInclusion_iff V).1 ⟨v, hV.symm⟩
  have hl (c : C _⦋0⦌) : Q (CartesianMonoidalCategory.lift (𝟙 P) (SSet.const c) ≫ l) := by
    refine hQ _ ?_ ?_
    · rw [Category.assoc, reassoc_of% h₂, hV₁, CartesianMonoidalCategory.lift_fst_assoc,
        Category.id_comp]
    · rw [Category.assoc, h₂]
      exact hV₂ c
  obtain ⟨t, ht⟩ := (exists_comp_mapsOverInclusion_iff (a := b) (p := g ≫ r) (Q := Q) l).2
    ⟨by rw [reassoc_of% h₂, hV₁], hl⟩
  refine ⟨⟨⟨t, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (mapsOverInclusion _ _ _), Category.assoc, ht, ← curry_natural_left, h₁, hU]
  · rw [← cancel_mono (mapsOverInclusion _ _ _), Category.assoc, hπ, reassoc_of% ht,
      ← curry_natural_right, h₂, hV]

private theorem vertexEquiv_symm_fst {Y T : SSet.{u}} (a : P ⟶ T) (p : Y ⟶ T)
    (F : (overMappingSpace (Over.mk a) (Over.mk p)) _⦋0⦌) :
    (functionSpaceVertexEquiv P Y).symm
        ((pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a)).app (op ⦋0⦌) F) =
      (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left :=
  functionSpaceVertexEquiv_symm_mapsOverInclusion (Q := fun _ ↦ True)
    ⟨F, (HigherToposTheory.mem_fullSubcategory_obj_zero _ F).2 trivial⟩

/-- A property of maps to `X` that is invariant under equivalence of maps over `S` gives an
invariant property of maps to `E`. -/
theorem isClosedUnderIsomorphisms_mapsOver_comp {a : P ⟶ S} {p : E ⟶ S} {c : S ⟶ B} (hb : a ≫ c = b)
    (hg : g ≫ r = p ≫ c)
    [(overMappingSpace (Over.mk a) (Over.mk p)).Quasicategory]
    [(overMappingSpace (Over.mk b) (Over.mk r)).Quasicategory] {Q : (P ⟶ X) → Prop}
    [ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (overMappingSpace (Over.mk b) (Over.mk r)).HomotopyCategory ↦
        Q (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left] :
    ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (overMappingSpace (Over.mk a) (Over.mk p)).HomotopyCategory ↦
        Q ((overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left ≫ g) := by
  have w : (pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a) ≫ (ihom P).map g) ≫
      (ihom P).map r = pullback.snd _ _ ≫ functionSpaceDiagramPoint b := by
    rw [Category.assoc, ← (ihom P).map_comp, hg, (ihom P).map_comp, ← Category.assoc,
      pullback.condition, Category.assoc, functionSpaceDiagramPoint_comp_map, hb]
  let ψ : overMappingSpace (Over.mk a) (Over.mk p) ⟶ overMappingSpace (Over.mk b) (Over.mk r) :=
    pullback.lift _ _ w
  have hψ (F : (overMappingSpace (Over.mk a) (Over.mk p)) _⦋0⦌) :
      (overMappingSpaceVertexEquiv _ _ (ψ.app (op ⦋0⦌) F)).left =
        (overMappingSpaceVertexEquiv _ _ F).left ≫ g := by
    rw [← vertexEquiv_symm_fst, ← vertexEquiv_symm_fst]
    refine (functionSpaceVertexEquiv P X).injective ((Equiv.apply_symm_apply _ _).trans
      (Eq.trans ?_ (functionSpaceVertexEquiv_post _ _)))
    exact (congrArg (fun k ↦ k.app (op ⦋0⦌) F) (pullback.lift_fst _ _ w)).trans
      (congrArg (((ihom P).map g).app (op ⦋0⦌)) (Equiv.apply_symm_apply _ _).symm)
  refine ⟨fun {F F'} e h ↦ ?_⟩
  obtain ⟨F, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective F
  obtain ⟨F', rfl⟩ := HomotopyCategory.objEquiv.symm.surjective F'
  have h' := ObjectProperty.prop_of_iso
    (fun F : (overMappingSpace (Over.mk b) (Over.mk r)).HomotopyCategory ↦
        Q (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left)
    ((mapHomotopyCategory ψ).mapIso e) ((congrArg Q (hψ F)).mpr h)
  exact (congrArg Q (hψ F')).mp h'

end HigherAlgebra.Quasicategory
