module

public import HigherAlgebra.Operad.KanFibers
public import HigherAlgebra.Quasicategory.OvercategoryBaseChange
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EquivalenceCore
import HigherToposTheory.Chapter5.CompactlyGeneratedEquivalence

/-!
# Tuples of inputs of an operadic arity

The groupoid of tuples at b is the part of the core of the slice at b
on active arrows. Its morphisms therefore permute the inputs compatibly
with the map to b. The tuple comparison restricts a map on slices to this
groupoid. Its target is Kan if the unary fiber of the target operad is Kan.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherAlgebra.Quasicategory
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.Tuples

open LeanFormalizations.Quasicategories (kanComplex_equivalenceCore)
open scoped SSet.modelCategoryQuillen

noncomputable section

variable {C O : SSet.{u}}

/-- The overcategory of a vertex. -/
abbrev sliceAt (c : C _⦋0⦌) : SSet.{u} :=
  simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)

/-- The map on slices with target the slice at the image vertex. -/
abbrev onSlice (f : C ⟶ O) (c : C _⦋0⦌) : sliceAt c ⟶ sliceAt (f.app (op ⦋0⦌) c) :=
  overcategoryMap (SSet.const_comp (X := (Δ[0] : SSet.{u})) c f)

/-- Read a vertex of the slice as an arrow to b. Activity means that only
the basepoint maps to the basepoint. -/
def isActiveVertex {b : FinitePointed.nerve.{u} _⦋0⦌} (α : (sliceAt b) _⦋0⦌) : Prop :=
  let e := (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    (simplicialOvercategoryVertexEquiv (SSet.const b : (Δ[0] : SSet.{u}) ⟶ _) α).val
  ∃ (M N : FinitePointed.{u}) (g : M ⟶ N), e = nerveEdge g ∧ g.toFun ⁻¹' {none} = {none}

/-- Tup at b (notation before HA 2.3.3.13). In the nerve of the ordinary
slice, equivalences are precisely the triangles with bijective input map.
Restrict the core to active objects, retaining all such bijections. -/
def tuples (b : FinitePointed.nerve.{u} _⦋0⦌) :
    (equivalenceCore (sliceAt b) : SSet.{u}).Subcomplex :=
  fullSubcategory _ fun x ↦
    isActiveVertex ((equivalenceCore (sliceAt b)).ι.app (op ⦋0⦌) (HomotopyCategory.objEquiv x))

/-- Forget the restriction to the groupoid of tuples. -/
def tupleInclusion (b : FinitePointed.nerve.{u} _⦋0⦌) :
    (tuples b : SSet.{u}) ⟶ sliceAt b :=
  (tuples b).ι ≫ (equivalenceCore (sliceAt b)).ι

variable (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O)

/-- Base change of the slice map along t. The source structure map is
the composite on slices, so the two target vertices agree strictly. -/
def comparison (c : C _⦋0⦌) {K : SSet.{u}}
    (t : K ⟶ sliceAt (p.app (op ⦋0⦌) (f.app (op ⦋0⦌) c))) :
    pullback (onSlice f c ≫ onSlice p (f.app (op ⦋0⦌) c)) t ⟶
      pullback (onSlice p (f.app (op ⦋0⦌) c)) t :=
  pullback.lift (pullback.fst _ _ ≫ onSlice f c) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

/-- The comparison over all tuples is a weak homotopy equivalence at each object. -/
def IsTupleEquivalence : Prop :=
  ∀ c : C _⦋0⦌, simplicialGeometricWeakEquivalences
    (comparison p f c (tupleInclusion ((f ≫ p).app (op ⦋0⦌) c)))

end

/-- The full subcategory of the core on active arrows is the core
of the full subcategory on those arrows. -/
theorem kanComplex (b : FinitePointed.nerve.{u} _⦋0⦌) : (tuples b : SSet.{u}).KanComplex := by
  let X := sliceAt b
  let P : ObjectProperty X.HomotopyCategory := fun z ↦ isActiveVertex (HomotopyCategory.objEquiv z)
  let : X.Quasicategory := quasicategory_simplicialOvercategory _
  let : (fullSubcategory X P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  let := kanComplex_equivalenceCore (fullSubcategory X P : SSet.{u})
  let e := CompactlyGeneratedEquivalence.equivalenceCoreFullSubcategoryIso P
  have : HomotopicalAlgebra.Fibration e.inv :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      ((HomotopicalAlgebra.fibrations SSet.{u}).of_isIso _)
  have hk := HomotopicalAlgebra.isFibrant_of_fibration e.inv
  exact hk

private theorem atSpecifiedDiagram {O : SSet.{u}} [O.Quasicategory]
    {p : O ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    (h : (nerveFiber p (FinitePointed.obj 1)).KanComplex)
    {I K : SSet.{u}} [K.KanComplex] {d : I ⟶ O} {d' : I ⟶ FinitePointed.nerve.{u}}
    (w : d ≫ p = d') (t : K ⟶ simplicialOvercategory d') :
    (pullback (overcategoryMap w) t).KanComplex := by
  subst d'
  rw [overcategoryMap_eq_postcomp]
  exact hp.kanComplex_overcategoryPullback h d t

/-- Exactly the target of the tuple comparison, with the operad and unary
fiber hypotheses used by the statement of HA 2.3.3.14. -/
theorem kanComplex_target {O : SSet.{u}} [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u})
    (ho : IsInfinityOperad p) (hu : (nerveFiber p (FinitePointed.obj 1)).KanComplex) (x : O _⦋0⦌) :
    (pullback (onSlice p x) (tupleInclusion (p.app (op ⦋0⦌) x))).KanComplex := by
  have := kanComplex (p.app (op ⦋0⦌) x)
  exact atSpecifiedDiagram (p := p) ho hu (SSet.const_comp (X := (Δ[0] : SSet.{u})) x p) _

end HigherAlgebra.Operad.Tuples
