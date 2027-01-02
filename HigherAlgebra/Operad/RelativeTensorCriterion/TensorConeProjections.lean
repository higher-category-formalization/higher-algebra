module

public import HigherAlgebra.Monoidal.RelativeTensorFunctor.FiberOneRestriction
public import HigherAlgebra.Operad.ConcatenationUniqueness
import HigherAlgebra.Operad.InertDecompositions
import HigherAlgebra.Quasicategory.NerveCommaObject

/-!
# Projections of the cone of a bimodule tuple to its entries

An object of the model of the tensor correspondence in degree one is a finite family of unary
objects. Its cone projects to the cones of the unary objects. We show that the projections
decompose the underlying finite pointed sets into blocks. Hence a map to an ∞-operad which sends
these projections to coCartesian edges carries the cone to a map with projection data.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.FinitePointed (IsInert ρ)
open HigherAlgebra.Operad.ConcatenationUniqueness
open HigherAlgebra.Operad.SmashPattern (Decomposition decomposition_of_existsUnique decomposition_ρ
  ordinary)
open HigherAlgebra.Operad.StrictConcatenation (actSub)
open HigherToposTheory (IsCocartesianEdge nerveEdge nerveVertex simplicialRightConeVertex)
open HigherToposTheory.SliceClassification (homEdge_yoneda)
open HigherToposTheory (simplicialJoin simplicialJoinBifunctor
  simplicialJoinInl simplicialJoinInr)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Monoidal.RelativeTensorFunctor

noncomputable section

variable {Tens : Type u} [SmallCategory Tens]
  {eObj : Tens ≃ TensObj.{u}}
  {eHom : ∀ x y : Tens, (x ⟶ y) ≃ TensHom (eObj x) (eObj y)}
  {hid : ∀ x : Tens, (eHom x x (𝟙 x)).1 = ((𝟙 (eObj x).1, fun a b ↦ a = b), 𝟙 ⦋(eObj x).2.1⦌)}
  {hcomp : ∀ {x y z : Tens} (f : x ⟶ y) (g : y ⟶ z),
    (eHom x z (f ≫ g)).1 =
      (((eHom x y f).1.1.1 ≫ (eHom y z g).1.1.1,
        fun a b ↦ ∃ p q, (eHom x y f).1.1.1.toFun (some a) = some p ∧
          (eHom x y f).1.1.1.toFun (some b) = some q ∧
          (eHom y z g).1.1.2 p q ∧ (p = q → (eHom x y f).1.1.2 a b)),
       (eHom y z g).1.2 ≫ (eHom x y f).1.2)}
  (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)

/-- The projections of a tuple to its entries form a decomposition. -/
theorem decomposition_rhoTensSucc :
    Decomposition fun j ↦ (tensSuccCatToFin Tens eObj eHom hid hcomp).map (rhoTensSucc Y hY j) := by
  have cast {M : FinitePointed.{u}} {N N' : ordinary M → FinitePointed.{u}} (hN : ∀ j, N j = N' j)
      {f : ∀ j, M ⟶ N j} (hf : Decomposition f) : Decomposition fun j ↦ f j ≫ eqToHom (hN j) := by
    obtain rfl : N = N' := funext hN
    simpa using hf
  rw [funext (rhoTensSucc_fin Y hY)]
  exact cast _ (decomposition_ρ (eObj Y.obj).1)

/-- The projections of the objects in the base of the cone of a tuple form a decomposition. -/
theorem decomposition_etaJ (x : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) :
    Decomposition fun j ↦ (tensSuccCatToFin Tens eObj eHom hid hcomp).map (etaJ Y hY j x) := by
  refine decomposition_of_existsUnique (fun j ↦ etaJ_isInert Y hY j x) fun m ↦ ?_
  have cast {x x' y y' : TensObj.{u}} (hx : x = x') (hy : y = y') (t : TensHom x' y')
      (m : ordinary x.1) : (tensHomCastBoth hx hy t).1.1.1.toFun (some m) ≠ none ↔
        t.1.1.1.toFun (some ⟨Fin.cast (congrArg (fun z : TensObj.{u} ↦ z.1.arity) hx) m.down⟩) ≠
          none := by
    subst hx hy
    rfl
  let h₀ : eObj (phiObj Y hY x).obj.obj = phiObjTens Y hY x := eObj.apply_symm_apply _
  let a : Fin (phiObjTens Y hY x).1.arity :=
    Fin.cast (congrArg (fun z : TensObj.{u} ↦ z.1.arity) h₀) m.down
  have key (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) :
      ((tensSuccCatToFin Tens eObj eHom hid hcomp).map (etaJ Y hY j x)).toFun (some m) ≠ none ↔
        (finSigmaFinEquiv.symm a).1 = j.down := by
    change (eHom _ _ (etaJ Y hY j x).1.1).1.1.1.toFun (some m) ≠ none ↔ _
    dsimp only [etaJ]
    rw [Equiv.apply_symm_apply]
    refine (cast _ _ _ m).trans ?_
    have h := (etaJRaw Y hY j x).choose_spec.2.2
    rw [Option.ne_none_iff_exists']
    refine ⟨fun ⟨b, hb⟩ ↦ ((h _ b).1 hb).1, fun hj ↦ ?_⟩
    let z : Fin (eObj (tensCoordinate Y hY j).obj).1.arity :=
      ⟨0, by rw [tensCoordinate_arity]; exact Nat.zero_lt_one⟩
    have hlen : blockLen Y hY x (finSigmaFinEquiv.symm a).1 = _ :=
      (congrArg (blockLen Y hY x) hj).trans (tensCoordinate_block Y hY j x z)
    refine ⟨⟨finSigmaFinEquiv ⟨z, Fin.cast hlen (finSigmaFinEquiv.symm a).2⟩⟩, (h _ _).2 ⟨hj, ?_⟩⟩
    rw [Equiv.symm_apply_apply]
    rfl
  exact ⟨⟨(finSigmaFinEquiv.symm a).1⟩, (key _).2 rfl, fun j hj ↦
    congrArg ULift.up ((key j).1 hj).symm⟩

/-- If a map to an ∞-operad sends the projections to coCartesian edges, then the cone of a tuple is
carried to a map with coCartesian projections to the cones of its entries. -/
theorem exists_hasProjectionData_relCostructuredCone {X : SSet.{u}}
    {p : X ⟶ FinitePointed.nerve.{u}}
    {F : nerve (TensSuccCat Tens eObj eHom hid hcomp) ⟶ X}
    (hF : F ≫ p = nerveMap (tensSuccCatToFin Tens eObj eHom hid hcomp))
    (hη : ∀ j x, IsCocartesianEdge p (nerveEdge (etaJ Y hY j x) ≫ F))
    (hρ : ∀ j, IsCocartesianEdge p (nerveEdge (rhoTensSucc Y hY j) ≫ F))
    (a : Fin (eObj Y.obj).1.arity → (_ ⟶ (actSub p : SSet.{u})))
    (ha : ∀ i, a i ≫ (actSub p).ι =
      simplicialJoinBifunctor.map (nerveMap (restrictQFunctor Y hY ⟨i⟩) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        relCostructuredCone (phiFunctor (tensCoordinate Y hY ⟨i⟩) rfl) ≫ F) :
    ∃ b β, HasProjectionData p (relCostructuredCone (phiFunctor Y hY) ≫ F) b a β := by
  let K := nerve (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ)
  let L := phiFunctor Y hY
  let P := tensSuccCatToFin Tens eObj eHom hid hcomp
  let H (i : Fin (eObj Y.obj).1.arity) := rhoConeHomotopy Y hY ⟨i⟩ F
  let base (x : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) :
      (simplicialJoin K (Δ[0] : SSet.{u})) _⦋0⦌ :=
    (simplicialJoinInl K Δ[0]).app (op ⦋0⦌) (nerveVertex x)
  have edgeBase (i x) : lift (SSet.const (base x)) (𝟙 Δ[1]) ≫ (H i).h =
      nerveEdge (etaJ Y hY ⟨i⟩ x) ≫ F :=
    (homEdge_yoneda (H i) (base x)).symm.trans (rhoConeHomotopy_inl Y hY ⟨i⟩ F x)
  have edgePoint (i) : lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1]) ≫ (H i).h =
      nerveEdge (rhoTensSucc Y hY ⟨i⟩) ≫ F :=
    (homEdge_yoneda (H i) _).symm.trans (rhoConeHomotopy_apex Y hY ⟨i⟩ F)
  have proj {y z : TensSuccCat Tens eObj eHom hid hcomp} (g : y ⟶ z) :
      (nerveEdge g ≫ F) ≫ p = nerveEdge (P.map g) := by
    rw [Category.assoc, hF, Quasicategory.nerveEdge_comp_nerveMap]
  have hb : (relCostructuredCone L ≫ F) ≫ p = relCostructuredCone L ≫ nerveMap P := by
    rw [Category.assoc, hF]
  -- Each vertex of the cone is a vertex of the base or the cone point.
  have vertex {Q : (simplicialJoin K (Δ[0] : SSet.{u})) _⦋0⦌ → Prop} (hQ : ∀ x, Q (base x))
      (hQ' : Q (simplicialRightConeVertex K)) (d) : Q d := by
    rcases HigherToposTheory.simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u}) d with
      ⟨k, rfl⟩ | ⟨k, rfl⟩
    · obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective k
      exact hQ x
    · obtain rfl : k = SSet.yonedaEquiv (𝟙 Δ[0]) := SSet.yonedaEquiv.symm.injective
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
      exact hQ'
  refine ⟨_, fun i ↦ (H i).h ≫ p, hb, ?_, fun i ↦
    ⟨(H i).h, (H i).h₀, (H i).h₁.trans (ha i).symm, rfl, ?_⟩⟩
  · refine vertex (fun x ↦ ?_) ?_
    · refine ⟨_, _, fun i ↦ P.map (etaJ Y hY ⟨i⟩ x), ?_, decomposition_etaJ Y hY x, fun i ↦
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) (edgeBase i x))).trans (proj _)⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (· ≫ nerveMap
        (relJoinFunctor L) ≫ nerveMap P) inl_relJoinPt) (op ⦋0⦌)) (nerveVertex x)).trans ?_
      exact ComposableArrows.ext₀ rfl
    · refine ⟨_, _, fun i ↦ P.map (rhoTensSucc Y hY ⟨i⟩), ?_, decomposition_rhoTensSucc Y hY,
        fun i ↦
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) (edgePoint i))).trans (proj _)⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (· ≫ nerveMap P)
        (inr_relCostructuredCone L)) (op ⦋0⦌)) (SSet.yonedaEquiv (𝟙 Δ[0]))).trans ?_
      exact ComposableArrows.ext₀ rfl
  · refine vertex (fun x ↦ ?_) ?_
    · exact (congrArg (IsCocartesianEdge p) (edgeBase i x)).mpr (hη _ _)
    · exact (congrArg (IsCocartesianEdge p) (edgePoint i)).mpr (hρ _)

end

end HigherAlgebra.Monoidal.RelativeTensorFunctor
