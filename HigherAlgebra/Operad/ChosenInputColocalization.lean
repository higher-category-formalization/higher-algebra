module

public import HigherAlgebra.Operad.CoproductDiagrams
public import HigherAlgebra.Operad.UnitalInclusions
public import HigherAlgebra.Quasicategory.ColocalizingEdge
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Quasicategory.CocartesianPrecomposition
import HigherAlgebra.Quasicategory.NervePullbackEdges
import HigherAlgebra.SimplicialSet.FullSubcomplexHomotopy
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import LeanFormalizations.Quasicategories.HomotopyPullbackFullness
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# A colocalization for objects with a chosen ordinary element

Let `P` be the pullback of an ∞-operad `X` along the forgetful functor from finite pointed sets with
a chosen ordinary element to finite pointed sets. If `X` is unital, then the objects of `P` over the
ordinary element of `⟨1⟩` form a coreflective subcategory: every object of `P` over a pair `(M, i)`
is the target of a colocalizing edge from such an object
(`IsInfinityOperad.exists_edge_isColocalizing`). This edge is a section of a coCartesian lift
of `ρ M i`.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HigherAlgebra.SimplicialSet Limits Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsInitial
  isIso_toKanHomotopyCategory_map_iff_of_kan rightMappingSpace rightMappingSpaceMap
  rightMappingSpacePostcompose toKanHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra

namespace FinitePointed.ChosenInput

/-- The ordinary element of `⟨1⟩`. -/
@[expose] def unit : ChosenInput.{u} := ⟨FinitePointed.obj 1, ⟨0⟩⟩

/-- The only morphism from the ordinary element of `⟨1⟩` to a given ordinary element. -/
@[expose] def fromUnit (A : ChosenInput.{u}) : unit ⟶ A :=
  ⟨inclusion A.1 A.2, rfl⟩

/-- The inert morphism to `⟨1⟩` that keeps the chosen element. -/
@[expose] def toUnit (A : ChosenInput.{u}) : A ⟶ unit :=
  ⟨ρ A.1 A.2, (comp_ρ_toFun_eq_some_iff (𝟙 A.1) A.2 _ _).2 rfl⟩

/-- There is only one morphism from the ordinary element of `⟨1⟩` to a given ordinary element. -/
theorem eq_fromUnit {A : ChosenInput.{u}} (f : unit ⟶ A) : f = fromUnit A := by
  refine Subtype.ext (Pointed.Hom.ext (funext fun x ↦ ?_))
  cases x with
  | none => exact f.1.map_point
  | some i =>
    obtain rfl : i = ⟨(0 : Fin 1)⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
    exact f.2

/-- The morphism `fromUnit A` is a section of `toUnit A`. -/
theorem fromUnit_comp_toUnit (A : ChosenInput.{u}) : fromUnit A ≫ toUnit A = 𝟙 unit :=
  (eq_fromUnit _).trans (eq_fromUnit _).symm

end FinitePointed.ChosenInput

namespace Operad

open FinitePointed (ChosenInput)
open FinitePointed.ChosenInput

variable {P X : SSet.{u}}

/-- The property of an object to lie over the ordinary element of `⟨1⟩`. -/
@[expose] def overUnit (b : P ⟶ nerve ChosenInput.{u}) : ObjectProperty P.HomotopyCategory :=
  fun T ↦ b.app (op ⦋0⦌) (HomotopyCategory.objEquiv T) = ComposableArrows.mk₀ unit

variable [P.Quasicategory] [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}} {a : P ⟶ X}
  {b : P ⟶ nerve ChosenInput.{u}}

/-- Let `e` be an edge of the pullback of a unital ∞-operad whose image in the ∞-operad is a
coCartesian lift of the morphism `ρ M i`, where `i` is the chosen element. Then `e` has a section
that is colocalizing for the objects over the ordinary element of `⟨1⟩`. -/
theorem IsInfinityOperad.exists_isColocalizing (hp : IsInfinityOperad p)
    (h₀ : ∀ x : X _⦋0⦌, p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      IsInitial X x) (sq : IsPullback a b p (nerveMap projection)) {w d : P _⦋0⦌} {e : Edge w d}
    {A : ChosenInput.{u}} (he : EdgeOver b e (toUnit A))
    (hc : IsCocartesianLift p (e.map a) (FinitePointed.ρ A.1 A.2)) :
    ∃ s : Edge d w, homMk s ≫ homMk e = 𝟙 _ ∧ IsColocalizing (overUnit b) s := by
  obtain ⟨s₀, hs₀, hs, hi⟩ := hp.exists_inclusion_edge h₀ hc
  have hd : b.app (op ⦋0⦌) d = ComposableArrows.mk₀ unit := he.target
  have hw : b.app (op ⦋0⦌) w = ComposableArrows.mk₀ A := he.source
  let k : Edge (b.app (op ⦋0⦌) d) (b.app (op ⦋0⦌) w) :=
    Edge.mk (ComposableArrows.mk₁ (fromUnit A)) ((nerve.edgeMk (fromUnit A)).src_eq.trans hd.symm)
      ((nerve.edgeMk (fromUnit A)).tgt_eq.trans hw.symm)
  obtain ⟨s, rfl, hsk⟩ := LeanFormalizations.Quasicategories.exists_edge_of_isPullback sq s₀ k
    (hs₀.trans (nerveMap_app_mk₁ projection (fromUnit A)).symm)
  have hsb : EdgeOver b s (fromUnit A) := congrArg Edge.edge hsk
  refine ⟨s, ?_, fun z hz ↦ ?_⟩
  · rw [← HomotopyCategory.homMk_id]
    refine homMk_comp_eq_of_isPullback sq hsb he
      ((fromUnit_comp_toUnit A).symm ▸ EdgeOver.id hd) (hs.trans ?_)
    rw [Edge.map_id, HomotopyCategory.homMk_id]
  · have hz' : b.app (op ⦋0⦌) z = ComposableArrows.mk₀ unit := hz
    obtain ⟨l₁, h₁, _⟩ := exists_isIso_mappingSpaceOver_of_isPullback_nerveMap sq (𝟙 unit)
      (fun g ↦ (eq_fromUnit g).trans (eq_fromUnit _).symm) hz' hd
    obtain ⟨l₂, h₂, _⟩ := exists_isIso_mappingSpaceOver_of_isPullback_nerveMap sq (fromUnit A)
      eq_fromUnit hz' hw
    have kan (x y : P _⦋0⦌) := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    have kan' (x y : X _⦋0⦌) := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let q := mappingSpaceOverPostcompose (a.app (op ⦋0⦌) z) (s.map a) hs₀
      (Category.id_comp (FinitePointed.inclusion A.1 A.2))
    let l₁' : rightMappingSpace z d ⟶ (mappingSpaceOver p (a.app (op ⦋0⦌) z) (a.app (op ⦋0⦌) d)
      (𝟙 (FinitePointed.obj 1)) : SSet.{u}) := l₁
    let l₂' : rightMappingSpace z w ⟶ (mappingSpaceOver p (a.app (op ⦋0⦌) z) (a.app (op ⦋0⦌) w)
      (FinitePointed.inclusion A.1 A.2) : SSet.{u}) := l₂
    have i₁ : IsIso l₁' := ‹_›
    have i₂ : IsIso l₂' := ‹_›
    have H : toKanHomotopyCategory.map (rightMappingSpacePostcompose z s ≫ l₂') =
        toKanHomotopyCategory.map (l₁' ≫ q) := by
      rw [HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy]
      refine nonempty_homotopy_of_comp_ι ?_
      rw [Category.assoc, Category.assoc, mappingSpaceOverPostcompose_ι, ← Category.assoc l₁',
        show l₂' ≫ (mappingSpaceOver p _ _ _).ι = _ from h₂,
        show l₁' ≫ (mappingSpaceOver p _ _ _).ι = _ from h₁,
        ← HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy, Functor.map_comp,
        Functor.map_comp]
      exact (HigherToposTheory.rightMappingSpacePostcompose_naturality_in_homotopyCategory
        a z s).symm
    have h := hi _ ((ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) z).trans
      ((congrArg ((nerveMap projection).app (op ⦋0⦌)) hz').trans (ComposableArrows.ext₀ rfl)))
    rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at h ⊢
    rw [Functor.map_comp, Functor.map_comp] at H
    have : IsIso (toKanHomotopyCategory.map q) := h
    exact IsIso.of_isIso_fac_right H

/-- Every object `w` of the pullback of a unital ∞-operad to pointed sets with a chosen ordinary
element is the target of a colocalizing edge `s` from an object over `⟨1⟩`. The edge `s` is a
section of an edge `e` over a coCartesian lift of a morphism `ρ N i`. -/
theorem IsInfinityOperad.exists_edge_isColocalizing (hp : IsInfinityOperad p)
    (h₀ : ∀ x : X _⦋0⦌, p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      IsInitial X x) (sq : IsPullback a b p (nerveMap projection)) (w : P _⦋0⦌) :
    ∃ (A : ChosenInput.{u}) (d : P _⦋0⦌) (e : Edge w d) (s : Edge d w), EdgeOver b e (toUnit A) ∧
      IsCocartesianLift p (e.map a) (FinitePointed.ρ A.1 A.2) ∧ homMk s ≫ homMk e = 𝟙 _ ∧
        IsColocalizing (overUnit b) s := by
  obtain ⟨A, hA⟩ : ∃ A : ChosenInput.{u}, b.app _ w = ComposableArrows.mk₀ A :=
    ⟨_, ComposableArrows.ext₀ rfl⟩
  obtain ⟨z, e, he⟩ := hp.1 A.1 _ (FinitePointed.ρ A.1 A.2) (FinitePointed.isInert_ρ A.1 A.2)
    (a.app _ w) (by
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, sq.w]
      exact (congrArg ((nerveMap projection).app _) hA).trans (ComposableArrows.ext₀ rfl))
  obtain ⟨d, rfl, hd⟩ := Types.exists_of_isPullback (sq.app (op ⦋0⦌)) z
    (ComposableArrows.mk₀ unit) (he.1.target.trans (ComposableArrows.ext₀ rfl).symm)
  obtain ⟨π, rfl, hπ⟩ := LeanFormalizations.Quasicategories.exists_edge_of_isPullback sq e
    (Edge.mk (ComposableArrows.mk₁ (toUnit A)) ((nerve.edgeMk _).src_eq.trans hA.symm)
      ((nerve.edgeMk (toUnit A)).tgt_eq.trans hd.symm))
    (he.1.trans (nerveMap_app_mk₁ projection (toUnit A)).symm)
  have hπ' : EdgeOver b π (toUnit A) := congrArg Edge.edge hπ
  obtain ⟨s, hs, hsc⟩ := hp.exists_isColocalizing h₀ sq hπ' he
  exact ⟨A, d, π, s, hπ', he, hs, hsc⟩

end Operad

end HigherAlgebra
