module

public import HASpec.Ch04.S02.S01.I026
import HABook.Ch04.S02.S01.I007
import HigherAlgebra.Operad.OperadFibrationCriterion
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherAlgebra.Quasicategory.NerveFiber
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.NervePullbackEdges
import HigherAlgebra.Quasicategory.CocartesianEdgePrecomposition
import HigherAlgebra.Quasicategory.MappingSpacePullback
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter2.CocartesianEdges
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter1.StrictRightMappingComposition
import HigherAlgebra.SimplicialSet.FullSubcomplexEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter3.OppositeDiagramNotation
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping

import HigherAlgebra.FinitePointed.OrthogonalFactorization
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimit
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.ProductProjection
import all HigherAlgebra.Quasicategory.CocartesianLifts

import all HigherToposTheory.Chapter2.HomotopyCartesianSquares
import all HigherToposTheory.Chapter2.LocallyCartesianCriterion

import HigherAlgebra.Operad.InfinityOperad

open CategoryTheory HigherAlgebra HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherAlgebra.SimplicialSet (nonempty_homotopy_of_comp_ι)
open HigherToposTheory hiding rightMappingSpace rightMappingSpaceMap
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms isIso_toKanHomotopyCategory_map_iff_of_kan
  rightMappingSpace rightMappingSpaceMap rightMappingSpacePostcompose rightMappingSpaceVertexEquiv
  isTerminal_rightMappingSpace_stdSimplex toKanHomotopyCategory)
open SSet.HomotopyCategory (homMk homMk_comp_homMk homMk_id)
open scoped Simplicial

universe u

namespace HABook

/-- Choose the coCartesian lift of the unary action and put its target in the strict module fiber. -/
private theorem exists_actionLift {B : Type u} [SmallCategory B] {C : SSet.{u}}
    {q : C ⟶ nerve B} (hq : IsCocartesianFibration q) {S T : B} (act : S ⟶ T)
    {x : C _⦋0⦌} (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ S) :
    ∃ (m : (nerveFiber q T) _⦋0⦌) (φ : Edge x ((nerveFiberι q T).app (op ⦋0⦌) m)),
      IsCocartesianLift q φ act := by
  obtain ⟨y, φ, hφ, hc⟩ := exists_cocartesian_edge hq (nerve.edgeMk act) hx
  have ho : EdgeOver q φ act := hφ
  obtain ⟨m, hm⟩ := exists_nerveFiber_vertex ho.target
  exact ⟨m, Edge.mk φ.edge φ.src_eq (φ.tgt_eq.trans hm.symm), ho, hc⟩

/-- Lift an algebra operation in the restriction, retaining the actual simplex required
by the pseudo-enrichment comparison in the total operad. -/
private theorem exists_algebraLift {A B : Type u} [SmallCategory A] [SmallCategory B]
    {C : SSet.{u}} {q : C ⟶ nerve B} (F : A ⥤ B)
    (ha : IsCocartesianFibration (pullback.snd q (nerveMap F)))
    {S T : A} (f : S ⟶ T) {x : C _⦋0⦌} (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ (F.obj S)) :
    ∃ (y : C _⦋0⦌) (α : Edge x y), EdgeOver q α (F.map f) ∧
      ∃ e : (Δ[1] : SSet.{u}) ⟶ pullback q (nerveMap F),
        e ≫ pullback.fst q (nerveMap F) = SSet.yonedaEquiv.symm α.edge ∧
        IsCocartesianEdge (pullback.snd q (nerveMap F)) e := by
  let a := pullback.fst q (nerveMap F)
  let b := pullback.snd q (nerveMap F)
  have sq : IsPullback a b q (nerveMap F) := IsPullback.of_hasPullback _ _
  obtain ⟨x₀, hx₀, hx₀'⟩ : ∃ x₀ : (pullback q (nerveMap F)) _⦋0⦌,
      a.app _ x₀ = x ∧ b.app _ x₀ = ComposableArrows.mk₀ S :=
    Types.exists_of_isPullback (sq.app (op ⦋0⦌)) _ _ (hx.trans (ComposableArrows.ext₀ rfl))
  subst x
  have ib : InnerFibration b :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge b).1 ha).1
  have : (pullback q (nerveMap F)).Quasicategory :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory b).1 ib
  obtain ⟨y₀, e, he, hc⟩ := exists_cocartesian_edge ha (nerve.edgeMk f) hx₀'
  have ho : EdgeOver b e f := he
  exact ⟨_, e.map a, ho.map_of_isPullback sq, _, SSet.yonedaEquiv_symm_comp e.edge a, hc⟩

/-- The strict-fiber comparison of HTT 2.4.4.3 over a simplex, at its initial vertex. -/
private theorem isIso_postcompose_at_zero {P : SSet.{u}} [P.Quasicategory]
    (p : P ⟶ Δ[2]) {x a b : P _⦋0⦌} (e : Edge a b)
    (hx : p.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 0)
    (he : HigherToposTheory.IsCartesianEdge p (SSet.yonedaEquiv.symm e.edge)) :
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x e)) := by
  let f := SSet.yonedaEquiv.symm e.edge
  let v : (Δ[0] : SSet.{u}) ⟶ P := SSet.const x
  have hv : SSet.yonedaEquiv (v ≫ p) 0 = 0 := by
    change SSet.yonedaEquiv ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ P) ≫ p) 0 = _
    rw [SSet.const_comp, SSet.yonedaEquiv_const, hx]
    rfl
  have : IsIso (cartesianEdgeFiberSquareBottom p f v) :=
    isIso_of_isTerminal (isTerminalSimplicialOvercategoryFiberStdSimplex _ _ (by rw [hv]; exact Fin.zero_le _))
      (isTerminalSimplicialOvercategoryFiberStdSimplex _ _ (by rw [hv]; exact Fin.zero_le _)) _
  apply (rightMappingSpacePostcompose_iff_cartesianEdgeFiberSquareTop x e).1
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  exact (trivialKanFibrations_cartesianEdgeFiberSquareTop_iff p f v).2
    (trivialKanFibrations_cartesianEdgeFiberComparison he v)

/-- A point mapping space in a standard simplex has its single prescribed edge. -/
private theorem edge_eq_of_isTerminal_mappingSpace {P : SSet.{u}} {x y : P _⦋0⦌}
    (h : IsTerminal (rightMappingSpace x y)) (e e' : Edge x y) : e = e' := by
  let E := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y
  apply E.symm.injective
  have w := h.hom_ext (SSet.const (E.symm e) : (Δ[0] : SSet.{u}) ⟶ _)
    (SSet.const (E.symm e'))
  rw [← SSet.yonedaEquiv_const (E.symm e), ← SSet.yonedaEquiv_const (E.symm e'), w]

private theorem triangleFaceVertex (i : Fin 3) (j : Fin 2) :
    (Δ[2] : SSet.{u}).δ j (SSet.yonedaEquiv (stdSimplex.δ i : Δ[1] ⟶ Δ[2])) =
      stdSimplex.obj₀Equiv.symm (i.succAbove (j.succAbove 0)) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp]
  change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ j) ≫
    stdSimplex.map (SimplexCategory.δ i) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) = _
  rw [← stdSimplex.map_comp, SSet.yonedaEquiv_map]
  apply stdSimplex.obj₀Equiv.injective
  rfl

/-- Transport across the triangle `f, g`, keeping the two prescribed operations of the nerve. -/
private theorem hasInverse_mappingSpaceOverPostcompose_of_cartesian
    {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B}
    {L M N : B} {x y z : C _⦋0⦌} (f : L ⟶ M) {g : M ⟶ N} {e : Edge y z}
    (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ L) (he : EdgeOver q e g)
    (hc : HigherToposTheory.IsCartesianEdge q (SSet.yonedaEquiv.symm e.edge)) :
    HasSimplicialHomotopyInverse (mappingSpaceOverPostcompose (p := q) (f := f) x e he rfl) := by
  let t := NerveSimplices.triangle f g
  let P := pullback q t
  let a : P ⟶ C := pullback.fst q t
  let p : P ⟶ Δ[2] := pullback.snd q t
  let pb : IsPullback a p q t := IsPullback.of_hasPullback q t
  have : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have : InnerFibration p := (innerFibration_iff p).2
    (innerFibrations.of_isPullback pb (mem_innerFibrations q))
  have : P.Quasicategory := quasicategory_of_innerFibration p
  let b₀ : (Δ[0] : SSet.{u}) ⟶ Δ[2] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have h₀ : SSet.const x ≫ q = b₀ ≫ t := by
    have hd : b₀ = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, triangleFaceVertex]
      rfl
    rw [hd, Category.assoc, NerveSimplices.triangle_face01, NerveSimplices.edge_source,
      SSet.const_comp, hx]
    exact (SSet.yonedaEquiv_symm_zero _).symm
  let vx := pb.lift (SSet.const x) b₀ h₀
  let x' := SSet.yonedaEquiv vx
  have hax : a.app (op ⦋0⦌) x' = x := by
    rw [← SSet.yonedaEquiv_comp, pb.lift_fst, SSet.yonedaEquiv_const]
  have hpx : p.app (op ⦋0⦌) x' = stdSimplex.obj₀Equiv.symm 0 := by
    rw [← SSet.yonedaEquiv_comp, pb.lift_snd, SSet.yonedaEquiv_const]
  let d := SSet.yonedaEquiv.symm e.edge
  let δ₀ : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ 0
  have hd : d ≫ q = δ₀ ≫ t := by
    rw [NerveSimplices.triangle_face12, SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm he
  let de := pb.lift d δ₀ hd
  let e' := Edge.mk' (SSet.yonedaEquiv de)
  let y' := P.δ 1 (SSet.yonedaEquiv de)
  let z' := P.δ 0 (SSet.yonedaEquiv de)
  have hae : a.app (op ⦋1⦌) e'.edge = e.edge := by
    change a.app (op ⦋1⦌) (SSet.yonedaEquiv de) = e.edge
    rw [← SSet.yonedaEquiv_comp, pb.lift_fst, Equiv.apply_symm_apply]
  have hay : a.app (op ⦋0⦌) y' = y := by
    rw [← e.src_eq, ← hae, SSet.δ_naturality_apply]
    rfl
  have haz : a.app (op ⦋0⦌) z' = z := by
    rw [← e.tgt_eq, ← hae, SSet.δ_naturality_apply]
    rfl
  have hpe : p.app (op ⦋1⦌) e'.edge = SSet.yonedaEquiv δ₀ := by
    change p.app (op ⦋1⦌) (SSet.yonedaEquiv de) = _
    rw [← SSet.yonedaEquiv_comp, pb.lift_snd]
  have hpy : p.app (op ⦋0⦌) y' = stdSimplex.obj₀Equiv.symm 1 := by
    rw [show y' = _ from e'.src_eq.symm, SSet.δ_naturality_apply, hpe]
    exact triangleFaceVertex 0 1
  have hpz : p.app (op ⦋0⦌) z' = stdSimplex.obj₀Equiv.symm 2 := by
    rw [show z' = _ from e'.tgt_eq.symm, SSet.δ_naturality_apply, hpe]
    exact triangleFaceVertex 0 0
  have he' : HigherToposTheory.IsCartesianEdge p (SSet.yonedaEquiv.symm e'.edge) := by
    apply HigherToposTheory.isCartesianEdge_of_isPullback pb
    rw [SSet.yonedaEquiv_symm_comp, hae]
    exact hc
  have hist : IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x' e')) :=
    isIso_postcompose_at_zero p e' hpx he'
  have hT₁ : IsTerminal (rightMappingSpace (p.app (op ⦋0⦌) x') (p.app (op ⦋0⦌) y')) := by
    rw [hpx, hpy]
    exact isTerminal_rightMappingSpace_stdSimplex (by decide : (0 : Fin 3) ≤ 1)
  have hT₂ : IsTerminal (rightMappingSpace (p.app (op ⦋0⦌) x') (p.app (op ⦋0⦌) z')) := by
    rw [hpx, hpz]
    exact isTerminal_rightMappingSpace_stdSimplex (by decide : (0 : Fin 3) ≤ 2)
  have hf₁ (j : Edge (p.app (op ⦋0⦌) x') (p.app (op ⦋0⦌) y')) :
      t.app (op ⦋1⦌) j.edge = ComposableArrows.mk₁ f := by
    let s := SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2])
    let hs : Edge (p.app (op ⦋0⦌) x') (p.app (op ⦋0⦌) y') :=
      Edge.mk s ((triangleFaceVertex 2 1).trans hpx.symm) ((triangleFaceVertex 2 0).trans hpy.symm)
    rw [edge_eq_of_isTerminal_mappingSpace hT₁ j hs]
    change t.app (op ⦋1⦌) (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) : Δ[1] ⟶ Δ[2])) = _
    rw [← SSet.yonedaEquiv_comp, NerveSimplices.triangle_face01]
    exact Equiv.apply_symm_apply _ _
  have hf₂ (j : Edge (p.app (op ⦋0⦌) x') (p.app (op ⦋0⦌) z')) :
      t.app (op ⦋1⦌) j.edge = ComposableArrows.mk₁ (f ≫ g) := by
    let s := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2])
    let hs : Edge (p.app (op ⦋0⦌) x') (p.app (op ⦋0⦌) z') :=
      Edge.mk s ((triangleFaceVertex 1 1).trans hpx.symm) ((triangleFaceVertex 1 0).trans hpz.symm)
    rw [edge_eq_of_isTerminal_mappingSpace hT₂ j hs]
    change t.app (op ⦋1⦌) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) : Δ[1] ⟶ Δ[2])) = _
    rw [← SSet.yonedaEquiv_comp, NerveSimplices.triangle_face02]
    exact Equiv.apply_symm_apply _ _
  obtain ⟨ι₁, w₁, H₁⟩ := exists_isIso_mappingSpaceOver_of_isPullback pb x' y' f hT₁ hf₁
  obtain ⟨ι₂, w₂, H₂⟩ := exists_isIso_mappingSpaceOver_of_isPullback pb x' z' (f ≫ g) hT₂ hf₂
  have he'' : EdgeOver q (e'.map a) g := (congrArg (q.app (op ⦋1⦌)) hae).trans he
  have hinv : HasSimplicialHomotopyInverse
      (mappingSpaceOverPostcompose (p := q) (f := f) (a.app (op ⦋0⦌) x') (e'.map a) he'' rfl) := by
    let E := mappingSpaceOverPostcompose (p := q) (f := f) (a.app (op ⦋0⦌) x') (e'.map a) he'' rfl
    let K := toKanHomotopyCategory.{u}
    have : (rightMappingSpace (a.app (op ⦋0⦌) x') (a.app (op ⦋0⦌) z')).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have H : Nonempty (SSet.Homotopy (ι₁ ≫ E) (rightMappingSpacePostcompose x' e' ≫ ι₂)) := by
      apply nonempty_homotopy_of_comp_ι
      rw [Category.assoc, mappingSpaceOverPostcompose_ι, reassoc_of% w₁, Category.assoc, w₂]
      apply (HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).1
      rw [Functor.map_comp, Functor.map_comp]
      exact HigherToposTheory.rightMappingSpacePostcompose_naturality_in_homotopyCategory a x' e'
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan E).1
    rw [← isIso_comp_left_iff (K.map ι₁) (K.map E), ← Functor.map_comp,
      (HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 H, Functor.map_comp]
    infer_instance
  have transport {y₀ z₀ : C _⦋0⦌} (e₀ : Edge y₀ z₀) (wy : y₀ = y) (wz : z₀ = z)
      (we : e₀.edge = e.edge) (he₀ : EdgeOver q e₀ g)
      (h : HasSimplicialHomotopyInverse (mappingSpaceOverPostcompose (p := q) (f := f) x e₀ he₀ rfl)) :
      HasSimplicialHomotopyInverse (mappingSpaceOverPostcompose (p := q) (f := f) x e he rfl) := by
    cases wy
    cases wz
    obtain rfl : e₀ = e := Edge.ext we
    exact h
  rw [hax] at hinv
  exact transport (e'.map a) hay haz hae he'' hinv

private abbrev oppositeNerveProjection {B : Type u} [SmallCategory B] {C : SSet.{u}}
    (q : C ⟶ nerve B) : C.op ⟶ nerve Bᵒᵖ :=
  opFunctor.map q ≫ (nerveOpIso B).inv

private theorem nerveOpIso_edge {B : Type u} [SmallCategory B] {S T : B} (f : S ⟶ T) :
    (nerveOpIso B).hom.app (op ⦋1⦌) (ComposableArrows.mk₁ f.op) =
      opObjEquiv.symm (ComposableArrows.mk₁ f) := by
  apply opObjEquiv.injective
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact ((Category.id_comp _).trans (Category.comp_id f)).symm

private theorem edgeOver_oppositeNerveProjection {B : Type u} [SmallCategory B] {C : SSet.{u}}
    (q : C ⟶ nerve B) {S T : B} (f : S ⟶ T) {x y : C.op _⦋0⦌} (e : Edge x y) :
    EdgeOver (oppositeNerveProjection q) e f.op ↔
      q.app (op ⦋1⦌) (opObjEquiv e.edge) = ComposableArrows.mk₁ f := by
  let ν := (nerveOpIso B).app (op ⦋1⦌)
  have ht : ν.inv (opObjEquiv.symm (ComposableArrows.mk₁ f)) = ComposableArrows.mk₁ f.op := by
    rw [← nerveOpIso_edge f]
    exact ConcreteCategory.congr_hom ν.hom_inv_id _
  change ν.inv (opObjEquiv.symm (q.app (op ⦋1⦌) (opObjEquiv e.edge))) = _ ↔ _
  rw [← ht]
  exact (CategoryTheory.mono_iff_injective ν.inv).1 inferInstance |>.eq_iff.trans opObjEquiv.symm.injective.eq_iff

private def moduleMappingSpace {B : Type u} [SmallCategory B] {C : SSet.{u}}
    (q : C ⟶ nerve B) (y x : C _⦋0⦌) {S T : B} (f : S ⟶ T) :
    (rightMappingSpace (opObjEquiv.symm y) (opObjEquiv.symm x)).Subcomplex :=
  { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
        q.app (op ⦋1⦌) (opObjEquiv
          (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv
            (opObjEquiv.symm y) (opObjEquiv.symm x)
            ((rightMappingSpace (opObjEquiv.symm y) (opObjEquiv.symm x)).map v.op s)).edge) =
          ComposableArrows.mk₁ f}
    map g s hs v := by simpa using hs (v ≫ g.unop) }

private theorem moduleMappingSpace_eq {B : Type u} [SmallCategory B] {C : SSet.{u}}
    (q : C ⟶ nerve B) (y x : C _⦋0⦌) {S T : B} (f : S ⟶ T) :
    moduleMappingSpace q y x f =
      mappingSpaceOver (oppositeNerveProjection q) (opObjEquiv.symm y) (opObjEquiv.symm x) f.op := by
  ext n s
  change (∀ v : ⦋0⦌ ⟶ n.unop, _) ↔ (∀ v : ⦋0⦌ ⟶ n.unop, _)
  exact forall_congr' fun _ ↦ (edgeOver_oppositeNerveProjection q f _).symm

section ReverseMappingSpaces

local notation "G" => toSimplicialGeometricHomotopyCategory

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]

private noncomputable def reversalIso (x y : X _⦋0⦌) :
    (G).obj (rightMappingSpace (opObjEquiv.symm y) (opObjEquiv.symm x)) ≅
      (G).obj (rightMappingSpace x y) := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  exact rightMappingSpaceHomotopyIso _ _ ≪≫ geometricHomOppositeIso x y ≪≫
    (rightMappingSpaceHomotopyIso x y).symm

private theorem exists_reversal (x y : X _⦋0⦌) :
    ∃ R : rightMappingSpace (opObjEquiv.symm y) (opObjEquiv.symm x) ⟶ rightMappingSpace x y,
      (G).map R = (reversalIso x y).hom ∧ HasSimplicialHomotopyInverse R := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (opObjEquiv.symm y) (opObjEquiv.symm x)
  obtain ⟨R, hR⟩ := surjective_map_into_kan_of_geometric_localization G (reversalIso x y).hom
  obtain ⟨S, hS⟩ := surjective_map_into_kan_of_geometric_localization G (reversalIso x y).inv
  refine ⟨R, hR, S, ?_, ?_⟩
  · rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization G, Functor.map_comp,
      hR, hS, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  · rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization G, Functor.map_comp,
      hS, hR, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

set_option backward.isDefEq.respectTransparency false in
private theorem reversal_naturality (p : X ⟶ Y) (x y : X _⦋0⦌) :
    (G).map (rightMappingSpaceMap (opFunctor.map p) (opObjEquiv.symm y) (opObjEquiv.symm x)) ≫
      (reversalIso (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)).hom =
    (reversalIso x y).hom ≫ (G).map (rightMappingSpaceMap p x y) := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : Y.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  rw [← cancel_mono (rightMappingSpaceHomotopyIso (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)).hom]
  simp only [reversalIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [rightMappingSpaceHomotopyIso_naturality p x y, Iso.inv_hom_id_assoc]
  refine (rightMappingSpaceHomotopyIso_naturality_assoc (opFunctor.map p) (opObjEquiv.symm y)
    (opObjEquiv.symm x) (geometricHomOppositeIso (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)).hom).trans ?_
  exact congrArg ((rightMappingSpaceHomotopyIso (opObjEquiv.symm y) (opObjEquiv.symm x)).hom ≫ ·)
    (geometricHomOppositeIso_naturality p x y)

set_option backward.isDefEq.respectTransparency false in
private theorem reversal_edgeOver_map {B : Type u} [SmallCategory B] (q : Y ⟶ nerve B)
    {M N : B} (f : M ⟶ N) (p : X ⟶ Y) (x y : X _⦋0⦌)
    (ht : IsTerminal (rightMappingSpace x y)) (a : Edge x y)
    {R : rightMappingSpace (opObjEquiv.symm (p.app (op ⦋0⦌) y))
      (opObjEquiv.symm (p.app (op ⦋0⦌) x)) ⟶ rightMappingSpace (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)}
    (hR : (G).map R = (reversalIso (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)).hom)
    (s : (rightMappingSpace (opObjEquiv.symm (p.app (op ⦋0⦌) y))
        (opObjEquiv.symm (p.app (op ⦋0⦌) x))) _⦋0⦌)
    (hs : (rightMappingSpaceVertexEquiv _ _ s).edge = (opEdge (a.map p)).edge) :
    EdgeOver q (a.map p) f ↔ EdgeOver q (rightMappingSpaceVertexEquiv _ _ (R.app _ s)) f := by
  obtain ⟨T, hT, -⟩ := exists_reversal x y
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)
  have H : Nonempty (SSet.Homotopy
      (T ≫ rightMappingSpaceMap p x y)
      (rightMappingSpaceMap (opFunctor.map p) (opObjEquiv.symm y) (opObjEquiv.symm x) ≫ R)) := by
    rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization G, Functor.map_comp,
      Functor.map_comp, hT, hR]
    exact (reversal_naturality p x y).symm
  let t := (rightMappingSpaceVertexEquiv _ _).symm (opEdge a)
  have ht' : (rightMappingSpaceMap (opFunctor.map p) (opObjEquiv.symm y)
      (opObjEquiv.symm x)).app _ t = s := by
    apply (rightMappingSpaceVertexEquiv _ _).injective
    rw [StrictCompositeObstruction.vertexEquiv_map]
    simp only [t, Equiv.apply_symm_apply]
    exact Edge.ext hs.symm
  have ha := edge_eq_of_isTerminal_mappingSpace ht (rightMappingSpaceVertexEquiv x y (T.app _ t)) a
  have h := edgeOver_iff_of_edge (p := q) (f := f)
    (Edge.ofSimplicialObjectHomotopy H.some.toSimplicialObjectHomotopy t)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, ht',
    StrictCompositeObstruction.vertexEquiv_map, ha] at h
  exact h

private theorem reversal_edgeOver {B : Type u} [SmallCategory B] (q : X ⟶ nerve B)
    {M N : B} (f : M ⟶ N) {x y : X _⦋0⦌}
    {R : rightMappingSpace (opObjEquiv.symm y) (opObjEquiv.symm x) ⟶ rightMappingSpace x y}
    (hR : (G).map R = (reversalIso x y).hom)
    (s : (rightMappingSpace (opObjEquiv.symm y) (opObjEquiv.symm x)) _⦋0⦌) :
    EdgeOver (oppositeNerveProjection q) (rightMappingSpaceVertexEquiv _ _ s) f.op ↔
      EdgeOver q (rightMappingSpaceVertexEquiv _ _ (R.app _ s)) f := by
  let e := rightMappingSpaceVertexEquiv _ _ s
  let d : Edge x y := Edge.mk (opObjEquiv e.edge) (by
    have h := e.tgt_eq
    rw [SSet.op_δ, show (0 : Fin 2).rev = 1 from rfl] at h
    exact opObjEquiv.symm.injective h) (by
    have h := e.src_eq
    rw [SSet.op_δ, show (1 : Fin 2).rev = 0 from rfl] at h
    exact opObjEquiv.symm.injective h)
  let I := (Δ[1] : SSet.{u})
  let p := SSet.yonedaEquiv.symm d.edge
  let a : Edge (X := I) (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (SSet.yonedaEquiv (𝟙 I)) (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id,
      stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id,
        stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const])
  have h : (a.map p).edge = opObjEquiv e.edge := by
    change p.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 I)) = d.edge
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hx := HigherToposTheory.edgeYoneda_source d
  have hy := HigherToposTheory.edgeYoneda_target d
  rw [edgeOver_oppositeNerveProjection]
  change q.app (op ⦋1⦌) (opObjEquiv e.edge) = _ ↔ _
  have aux {x' y' : X _⦋0⦌} (hx' : p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x')
      (hy' : p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y')
      (R' : rightMappingSpace (opObjEquiv.symm y') (opObjEquiv.symm x') ⟶ rightMappingSpace x' y')
      (hR' : (G).map R' = (reversalIso x' y').hom)
      (t : (rightMappingSpace (opObjEquiv.symm y') (opObjEquiv.symm x')) _⦋0⦌)
      (ht : (rightMappingSpaceVertexEquiv _ _ t).edge = (opEdge (a.map p)).edge) :
      EdgeOver q (a.map p) f ↔ EdgeOver q (rightMappingSpaceVertexEquiv _ _ (R'.app _ t)) f := by
    subst x' y'
    exact reversal_edgeOver_map q f p _ _ (isTerminal_rightMappingSpace_stdSimplex
      (by decide : (0 : Fin 2) ≤ 1)) a hR' t ht
  rw [← h]
  exact aux hx hy R hR s (by rw [opEdge_edge, h, Equiv.symm_apply_apply])

/-- Reverse a whole mapping space and its specified operation summand together.
Testing on the walking arrow ensures that the reversal selects the same operation. -/
private theorem exists_reversal_over {B : Type u} [SmallCategory B] (q : X ⟶ nerve B)
    {M N : B} (f : M ⟶ N) (x y : X _⦋0⦌) :
    ∃ (R : rightMappingSpace (opObjEquiv.symm y) (opObjEquiv.symm x) ⟶ rightMappingSpace x y)
      (r : (moduleMappingSpace q y x f : SSet.{u}) ⟶ (mappingSpaceOver q x y f : SSet.{u})),
      (G).map R = (reversalIso x y).hom ∧
      r ≫ (mappingSpaceOver q x y f).ι = (moduleMappingSpace q y x f).ι ≫ R ∧
      HasSimplicialHomotopyInverse r := by
  obtain ⟨R, hR, hi⟩ := exists_reversal x y
  rw [moduleMappingSpace_eq]
  have h : ∃ r : (mappingSpaceOver (oppositeNerveProjection q) (opObjEquiv.symm y)
      (opObjEquiv.symm x) f.op : SSet.{u}) ⟶ (mappingSpaceOver q x y f : SSet.{u}),
      r ≫ (mappingSpaceOver q x y f).ι =
        (mappingSpaceOver (oppositeNerveProjection q) (opObjEquiv.symm y)
          (opObjEquiv.symm x) f.op).ι ≫ R ∧ HasSimplicialHomotopyInverse r :=
    HigherAlgebra.SimplicialSet.exists_fullSubcategory_hasSimplicialHomotopyInverse hi
      (fun _ _ e ↦ edgeOver_iff_of_edge (p := q) (f := f) e) (reversal_edgeOver q f hR)
  obtain ⟨r, hr, hi'⟩ := h
  exact ⟨R, r, hR, hr, hi'⟩

end ReverseMappingSpaces

/-- The exact comparison, allowing the composite operation to be given by an equality. -/
private def compares {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    (q : C ⟶ nerve B) (z : C _⦋0⦌) {x y : C _⦋0⦌} (e : Edge x y)
    {S T U : B} (f : T ⟶ U) (h : S ⟶ U) : Prop :=
  letI : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  ∃ γ : (moduleMappingSpace q z y f : SSet.{u}) ⟶ (moduleMappingSpace q z x h : SSet.{u}),
    γ ≫ (moduleMappingSpace q z x h).ι = (moduleMappingSpace q z y f).ι ≫
      rightMappingSpacePostcompose (opObjEquiv.symm z) (opEdge e) ∧ HasSimplicialHomotopyInverse γ

section Ordinary

local notation "G" => toSimplicialGeometricHomotopyCategory
local notation "V" => HigherToposTheory.SimplicialMap.homotopyEnrichmentVertex

variable {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B}
  {L M N : B} {x y z : C _⦋0⦌} {e : Edge x y} {a : L ⟶ M}

private theorem reversal_postcompose (e : Edge x y) (z : C _⦋0⦌) :
    letI : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    (G).map (rightMappingSpacePostcompose (opObjEquiv.symm z) (opEdge e)) ≫
      (reversalIso x z).hom ≫ (rightMappingSpaceHomotopyIso x z).hom =
    (reversalIso y z).hom ≫ (rightMappingSpaceHomotopyIso y z).hom ≫
      homotopyHomPrecompose (homotopyEnrichmentEdge e) (V C z) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have h := geometricHomOppositeIso_postcompose (c := z) (homotopyEnrichmentEdge (opEdge e))
  rw [geometricHomOppositeIso_edge] at h
  simp only [reversalIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Iso.inv_hom_id_assoc]
  rw [rightMappingSpaceHomotopyIso_postcompose_assoc, h]

private theorem exists_restricted_map (he : EdgeOver q e a) (f : M ⟶ N) (z : C _⦋0⦌) :
    letI : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    ∃ γ : (moduleMappingSpace q z y f : SSet.{u}) ⟶ (moduleMappingSpace q z x (a ≫ f) : SSet.{u}),
      γ ≫ (moduleMappingSpace q z x (a ≫ f)).ι = (moduleMappingSpace q z y f).ι ≫
        rightMappingSpacePostcompose (opObjEquiv.symm z) (opEdge e) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have he' : EdgeOver (oppositeNerveProjection q) (opEdge e) a.op :=
    (edgeOver_oppositeNerveProjection q a _).2 (by rw [opEdge_edge, Equiv.apply_symm_apply]; exact he)
  rw [moduleMappingSpace_eq, moduleMappingSpace_eq]
  exact ⟨_, mappingSpaceOverPostcompose_ι (opObjEquiv.symm z) (opEdge e) he'
    (show f.op ≫ a.op = (a ≫ f).op from rfl)⟩

/-- The comparison over a prescribed operation is ordinary enriched precomposition
on that summand, with equivalence detected on the reviewed opposite map. -/
private theorem exists_ordinary_comparison (he : EdgeOver q e a) (f : M ⟶ N) (z : C _⦋0⦌) :
    ∃ θ : (mappingSpaceOver q y z f : SSet.{u}) ⟶ (mappingSpaceOver q x z (a ≫ f) : SSet.{u}),
      (G).map θ ≫ (G).map (mappingSpaceOver q x z (a ≫ f)).ι ≫
          (rightMappingSpaceHomotopyIso x z).hom =
        (G).map (mappingSpaceOver q y z f).ι ≫ (rightMappingSpaceHomotopyIso y z).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e) (V C z) ∧
      (compares q z e f (a ≫ f) ↔ HasSimplicialHomotopyInverse θ) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have kan {A D : B} (g : A ⟶ D) (w : C _⦋0⦌) :
      (moduleMappingSpace q z w g : SSet.{u}).KanComplex := by
    rw [moduleMappingSpace_eq]
    infer_instance
  obtain ⟨γ, hγ⟩ := exists_restricted_map he f z
  obtain ⟨R, r, hR, hr, hi⟩ := exists_reversal_over q f y z
  obtain ⟨S, s, hS, hs, hj⟩ := exists_reversal_over q (a ≫ f) x z
  obtain ⟨i, hi₁, hi₂⟩ := hi
  refine ⟨i ≫ γ ≫ s, ?_, ?_⟩
  · have hi' := (map_into_kan_eq_iff_homotopy_of_geometric_localization G _ _).2 hi₂
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at hi'
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ← (G).map_comp_assoc s _,
      hs, Functor.map_comp, hS, Category.assoc, ← (G).map_comp_assoc γ _, hγ, Functor.map_comp,
      Category.assoc, reversal_postcompose, ← hR, ← (G).map_comp_assoc _ R, ← hr,
      Functor.map_comp, Category.assoc, ← Category.assoc ((G).map i) ((G).map r), hi', Category.id_comp]
  · have hI := (isIso_toKanHomotopyCategory_map_iff_of_kan i).2 ⟨r, hi₂, hi₁⟩
    have hJ := (isIso_toKanHomotopyCategory_map_iff_of_kan s).2 hj
    rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, Functor.map_comp, Functor.map_comp,
      isIso_comp_left_iff, isIso_comp_right_iff, isIso_toKanHomotopyCategory_map_iff_of_kan]
    constructor
    · rintro ⟨δ, hδ, h⟩
      have hEq := (cancel_mono (moduleMappingSpace q z x (a ≫ f)).ι).1 (hδ.trans hγ.symm)
      exact hEq ▸ h
    · exact fun h ↦ ⟨γ, hγ, h⟩

end Ordinary

/-- Precomposition along the long edge of a triangle is the composite comparison.
If the second short edge induces an equivalence, it cancels from the test. -/
private theorem compares_triangle_iff {B : Type u} [SmallCategory B]
    {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B} {x y t z : C _⦋0⦌}
    {e : Edge x y} {d : Edge y t} {k : Edge x t} (τ : Edge.CompStruct e d k)
    {L M N U : B} {a : L ⟶ M} {b : M ⟶ N} {f : N ⟶ U} {g : M ⟶ U} {h : L ⟶ U}
    (he : EdgeOver q e a) (hd : EdgeOver q d b) (wb : b ≫ f = g) (wa : a ≫ g = h)
    (H : compares q z d f g) :
    compares q z k f h ↔ compares q z e g h := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let p := oppositeNerveProjection q
  let Z := opObjEquiv.symm z
  have opOver {A D : B} {i j : C _⦋0⦌} {l : Edge i j} {r : A ⟶ D} (hl : EdgeOver q l r) :
      EdgeOver p (opEdge l) r.op :=
    (edgeOver_oppositeNerveProjection q r _).2 (by rw [opEdge_edge, Equiv.apply_symm_apply]; exact hl)
  have criterion {A D : B} {i j : C _⦋0⦌} {l : Edge i j} {r : A ⟶ D} (hl : EdgeOver q l r)
      {s : D ⟶ U} {v : A ⟶ U} (w : r ≫ s = v) :
      compares q z l s v ↔ IsIso (toKanHomotopyCategory.map
        (mappingSpaceOverPostcompose (p := p) (f := s.op) Z (opEdge l) (opOver hl)
          (show s.op ≫ r.op = v.op from congrArg Quiver.Hom.op w))) := by
    unfold compares
    rw [moduleMappingSpace_eq, moduleMappingSpace_eq, isIso_toKanHomotopyCategory_map_iff_of_kan]
    constructor
    · rintro ⟨γ, hγ, hi⟩
      have hEq : mappingSpaceOverPostcompose (p := p) (f := s.op) Z (opEdge l) (opOver hl)
          (show s.op ≫ r.op = v.op from congrArg Quiver.Hom.op w) = γ := by
        apply (cancel_mono (mappingSpaceOver p Z _ v.op).ι).1
        rw [mappingSpaceOverPostcompose_ι]
        exact hγ.symm
      exact hEq.symm ▸ hi
    · exact fun hi ↦ ⟨_, mappingSpaceOverPostcompose_ι _ _ _ _, hi⟩
  have wk : (a ≫ b) ≫ f = h := by rw [Category.assoc, wb, wa]
  have hw := nonempty_homotopy_mappingSpaceOverPostcompose_comp Z
    (HigherToposTheory.opTriangle τ) (opOver hd) (opOver he) (opOver (he.comp τ hd))
    (show f.op ≫ b.op = g.op from congrArg Quiver.Hom.op wb)
    (show g.op ≫ a.op = h.op from congrArg Quiver.Hom.op wa)
    (show f.op ≫ (a ≫ b).op = h.op from congrArg Quiver.Hom.op wk)
  have hi := (criterion hd wb).1 H
  rw [criterion (he.comp τ hd) wk, criterion he wa,
    ← (HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 hw,
    Functor.map_comp, isIso_comp_left_iff]

/-- Transport the binary comparison across the two prefix comparisons, retaining
the map induced by the upper edge of the commuting diagram. -/
private theorem compares_of_prefix_square {B : Type u} [SmallCategory B]
    {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B} {x y x' y' z : C _⦋0⦌}
    {e : Edge x y} {d : Edge x' y'} {u : Edge x x'} {v : Edge y y'} {k : Edge x y'}
    (τ : Edge.CompStruct e v k) (σ : Edge.CompStruct u d k)
    {L M P Q N : B} {a : L ⟶ M} {b : P ⟶ Q} {r : L ⟶ P} {s : M ⟶ Q}
    {f : Q ⟶ N} {g : M ⟶ N} {h : P ⟶ N} {j : L ⟶ N}
    (he : EdgeOver q e a) (hd : EdgeOver q d b) (hu : EdgeOver q u r) (hv : EdgeOver q v s)
    (ws : s ≫ f = g) (wa : a ≫ g = j) (wb : b ≫ f = h) (wr : r ≫ h = j)
    (hU : compares q z u h j) (hV : compares q z v f g) (hD : compares q z d f h) :
    compares q z e g j :=
  (compares_triangle_iff τ he hv ws wa hV).1 ((compares_triangle_iff σ hu hd wb wr hD).2 hU)

/-- Both paths in the action square present the same two composites: the tensor
of the unchanged prefix, and the action on the last algebra and the module. -/
private theorem action_square_faces {C : SSet.{u}} [C.Quasicategory]
    {x y x' y' a m n : C _⦋0⦌} {e : Edge x y} {u : Edge x x'} {v : Edge y y'} {d : Edge x' y'}
    {ca : Edge y' a} {cm : Edge y' m} {pa : Edge x' a} {pm : Edge y m}
    {dx : Edge x a} {dy : Edge y a} {rx : Edge x n} {rs : Edge x' n}
    {φ : Edge n m}
    (ep : Edge.CompStruct e dy dx) (up : Edge.CompStruct u rs rx)
    (ua : Edge.CompStruct u pa dx) (va : Edge.CompStruct v ca dy)
    (da : Edge.CompStruct d ca pa)
    (em : ∃ l, Nonempty (Edge.CompStruct rx φ l) ∧ Nonempty (Edge.CompStruct e pm l))
    (dm : ∃ l, Nonempty (Edge.CompStruct rs φ l) ∧ Nonempty (Edge.CompStruct d cm l))
    (vm : Edge.CompStruct v cm pm) :
    homMk e ≫ homMk v ≫ homMk ca = homMk u ≫ homMk d ≫ homMk ca ∧
    homMk e ≫ homMk v ≫ homMk cm = homMk u ≫ homMk d ≫ homMk cm := by
  obtain ⟨_, ⟨σ₁⟩, ⟨σ₂⟩⟩ := em
  obtain ⟨_, ⟨σ₃⟩, ⟨σ₄⟩⟩ := dm
  constructor
  · rw [homMk_comp_homMk va, homMk_comp_homMk ep, homMk_comp_homMk da, homMk_comp_homMk ua]
  · rw [homMk_comp_homMk vm, homMk_comp_homMk σ₂, ← homMk_comp_homMk σ₁,
      homMk_comp_homMk σ₄, ← homMk_comp_homMk σ₃, ← Category.assoc, homMk_comp_homMk up]

/-- The two ways of applying the action and contracting its prefix need only agree
after projection to each output. Segal injectivity supplies the common diagonal. -/
private theorem compares_of_projected_square {B : Type u} [SmallCategory B]
    {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B} {x y x' y' z : C _⦋0⦌}
    {e : Edge x y} {d : Edge x' y'} {u : Edge x x'} {v : Edge y y'}
    {L M P Q N : B} {a : L ⟶ M} {b : P ⟶ Q} {r : L ⟶ P} {s : M ⟶ Q}
    {f : Q ⟶ N} {g : M ⟶ N} {h : P ⟶ N} {j : L ⟶ N}
    (he : EdgeOver q e a) (hd : EdgeOver q d b) (hu : EdgeOver q u r) (hv : EdgeOver q v s)
    (ws : s ≫ f = g) (wa : a ≫ g = j) (wb : b ≫ f = h) (wr : r ≫ h = j)
    (hU : compares q z u h j) (hV : compares q z v f g) (hD : compares q z d f h)
    (F : B ⥤ FinitePointed.{u}) (hSegal : Operad.HasSegalMappingSpaces (q ≫ nerveMap.{u, u} F))
    (w : F.map (a ≫ s) = F.map (r ≫ b))
    {t : ULift.{u} (Fin (F.obj Q).arity) → C _⦋0⦌} {c : ∀ i, Edge y' (t i)}
    (hc : ∀ i, IsCocartesianLift (q ≫ nerveMap.{u, u} F) (c i) (FinitePointed.ρ (F.obj Q) i))
    (comm : ∀ i, homMk e ≫ homMk v ≫ homMk (c i) = homMk u ≫ homMk d ≫ homMk (c i)) :
    compares q z e g j := by
  obtain ⟨k, ⟨τ⟩⟩ := exists_compStruct e v
  obtain ⟨l, ⟨σ⟩⟩ := exists_compStruct u d
  have project {k : Edge x y'} {m : L ⟶ Q} (hk : EdgeOver q k m) :
      EdgeOver (q ≫ nerveMap.{u, u} F) k (F.map m) :=
    (congrArg ((nerveMap.{u, u} F).app (op ⦋1⦌)) hk).trans (nerveMap_app_mk₁ F m)
  have hk := project (he.comp τ hv)
  have hl := project (hu.comp σ hd)
  rw [w] at hk
  have hkl : homMk k = homMk l := by
    apply (hSegal _ _ _ _ _ hl.source hl.target _ _ hc).homMk_eq hk hl
    intro i
    rw [← homMk_comp_homMk τ, ← homMk_comp_homMk σ, Category.assoc, Category.assoc]
    exact comm i
  obtain ⟨σ'⟩ := nonempty_compStruct_iff.2 ((homMk_comp_homMk σ).trans hkl.symm)
  exact compares_of_prefix_square τ σ' he hd hu hv ws wa wb wr hU hV hD

/-- Precomposition with a coCartesian edge gives the actual restricted comparison of the
reviewed statement, between the summands over `f` and `g ≫ f`. -/
private theorem exists_modulePrecomposition_of_cocartesian
    {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory] (q : C ⟶ nerve B)
    {L M N : B} {x y z : C _⦋0⦌} (f : M ⟶ N) {g : L ⟶ M} {e : Edge x y}
    (hz : q.app (op ⦋0⦌) z = ComposableArrows.mk₀ N) (he : EdgeOver q e g)
    (hc : IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge)) :
    let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    ∃ γ : (moduleMappingSpace q z y f : SSet.{u}) ⟶ (moduleMappingSpace q z x (g ≫ f) : SSet.{u}),
      γ ≫ (moduleMappingSpace q z x (g ≫ f)).ι = (moduleMappingSpace q z y f).ι ≫
        rightMappingSpacePostcompose (opObjEquiv.symm z) (opEdge e) ∧ HasSimplicialHomotopyInverse γ := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let q' := oppositeNerveProjection q
  have hz' : q'.app (op ⦋0⦌) (opObjEquiv.symm z) = ComposableArrows.mk₀ (op N) := by
    let ν := (nerveOpIso B).app (op ⦋0⦌)
    change ν.inv (opObjEquiv.symm (q.app (op ⦋0⦌) z)) = _
    rw [hz]
    have hv : ν.hom (ComposableArrows.mk₀ (op N)) = opObjEquiv.symm (ComposableArrows.mk₀ N) := by
      apply opObjEquiv.injective
      exact ComposableArrows.ext₀ rfl
    rw [← hv]
    exact ConcreteCategory.congr_hom ν.hom_inv_id _
  have he' : EdgeOver q' (opEdge e) g.op :=
    (edgeOver_oppositeNerveProjection q g _).2 (by
      rw [opEdge_edge, Equiv.apply_symm_apply]
      exact he)
  have hc' : HigherToposTheory.IsCartesianEdge q' (SSet.yonedaEquiv.symm (opEdge e).edge) := by
    refine HigherToposTheory.isCartesianEdge_of_isPullback (q := 𝟙 C.op)
      (p := opFunctor.map q) (g := (nerveOpIso B).hom)
      (IsPullback.of_horiz_isIso ⟨by simp [q']⟩) _ ?_
    rw [Category.comp_id]
    have hop : SSet.yonedaEquiv.symm (opEdge e).edge =
        LeanFormalizations.Quasicategories.opEdgeMap (SSet.yonedaEquiv.symm e.edge) := by
      rw [← opEdgeMap_unopEdge_self (SSet.yonedaEquiv.symm (opEdge e).edge)]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [MarkedSSet.yonedaEquiv_unopEdge, Equiv.apply_symm_apply, opEdge_edge,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hop]
    exact hc
  have w : f.op ≫ g.op = (g ≫ f).op := rfl
  rw [moduleMappingSpace_eq, moduleMappingSpace_eq]
  refine ⟨mappingSpaceOverPostcompose (p := q') (opObjEquiv.symm z) (opEdge e) he' w,
    mappingSpaceOverPostcompose_ι _ _ _ _, ?_⟩
  exact hasInverse_mappingSpaceOverPostcompose_of_cartesian f.op hz' he' hc'

/-- The arity-two comparison, once the edge realizing the action on the last input is
coCartesian. The source summand is over the unary action, and the target is over the binary action. -/
private theorem arityTwoComparison {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    (q : C ⟶ nerve B) {seq₂ seq₁ modColor : B} (act₁ : seq₁ ⟶ modColor) (act₂ : seq₂ ⟶ modColor)
    (idActR : seq₂ ⟶ seq₁) (hcomp : idActR ≫ act₁ = act₂)
    {Y₂ Y₁ N : C _⦋0⦌} (ψ : Edge Y₂ Y₁) (hN : q.app (op ⦋0⦌) N = ComposableArrows.mk₀ modColor)
    (hψ : EdgeOver q ψ idActR) (hc : IsCocartesianEdge q (SSet.yonedaEquiv.symm ψ.edge)) :
    letI : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    ∃ γ : (moduleMappingSpace q N Y₁ act₁ : SSet.{u}) ⟶ (moduleMappingSpace q N Y₂ act₂ : SSet.{u}),
      γ ≫ (moduleMappingSpace q N Y₂ act₂).ι = (moduleMappingSpace q N Y₁ act₁).ι ≫
        rightMappingSpacePostcompose (opObjEquiv.symm N) (opEdge ψ) ∧ HasSimplicialHomotopyInverse γ := by
  subst act₂
  exact exists_modulePrecomposition_of_cocartesian q act₁ hN hψ hc

/-- Detect a lift by its composites with the inert output projections. Only one
coCartesian lift over the given operation with the given source is needed. -/
private theorem isCocartesianEdge_of_targetProjections
    {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B}
    {b : nerve B ⟶ FinitePointed.nerve.{u}}
    (hinert : Operad.HasInertLifts (q ≫ b)) (hsegal : Operad.HasSegalMappingSpaces (q ≫ b))
    {x y : C _⦋0⦌} {S T : B} {f : S ⟶ T} (e : Edge x y) (he : EdgeOver q e f)
    (lift : ∃ (v : C _⦋0⦌) (k : Edge x v), IsCocartesianLift q k f)
    {M : FinitePointed.{u}} (hy : (q ≫ b).app (op ⦋0⦌) y = ComposableArrows.mk₀ M)
    {z : ULift.{u} (Fin M.arity) → C _⦋0⦌} {c : ∀ i, Edge y (z i)} {d : ∀ i, Edge x (z i)}
    (hc : ∀ i, IsCocartesianLift (q ≫ b) (c i) (FinitePointed.ρ M i))
    (hb : ∀ i, IsCocartesianEdge b (SSet.yonedaEquiv.symm (c i).edge ≫ q))
    (τ : ∀ i, Edge.CompStruct e (c i) (d i))
    (hd : ∀ i, IsCocartesianEdge q (SSet.yonedaEquiv.symm (d i).edge)) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have : InnerFibration (q ≫ b) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory (q ≫ b)).2 ‹_›
  obtain ⟨_, e', he'⟩ := lift
  obtain ⟨k, ⟨σ⟩, hk⟩ := exists_edge_of_isCocartesianEdge e' e he'.2 (he'.1.trans he.symm)
  have hkq : EdgeOver q k (𝟙 T) := hk.trans (he'.1.target ▸ nerve.σ₀_mk₀_eq T)
  have hkp : EdgeOver (q ≫ b) k (𝟙 M) := by
    have hdeg := hk.trans (congrArg ((nerve B).σ 0) (he'.1.target.trans he.target.symm))
    change b.app (op ⦋1⦌) (q.app (op ⦋1⦌) k.edge) = _
    rw [hdeg]
    exact (SSet.σ_naturality_apply b 0 (q.app (op ⦋0⦌) y)).trans
      ((congrArg (FinitePointed.nerve.σ 0) hy).trans (nerve.σ₀_mk₀_eq M))
  choose c' υ using fun i ↦ exists_compStruct k (c i)
  have hc' (i) : IsCocartesianEdge (q ≫ b) (SSet.yonedaEquiv.symm (c' i).edge) := by
    have hσ : Nonempty (Edge.CompStruct e' (c' i) (d i)) := by
      apply nonempty_compStruct_iff.2
      rw [← HomotopyCategory.homMk_comp_homMk (υ i).some, ← Category.assoc,
        HomotopyCategory.homMk_comp_homMk σ, HomotopyCategory.homMk_comp_homMk (τ i)]
    have hq' := (isCocartesianEdge_iff_of_compStruct hσ.some he'.2).2 (hd i)
    obtain ⟨V, hV⟩ : ∃ V : B, q.app (op ⦋0⦌) (z i) = ComposableArrows.mk₀ V :=
      nerveEquiv.symm.surjective _ |>.imp fun _ h ↦ h.symm
    obtain ⟨u, hu⟩ := exists_edgeOver (c i) he.target hV
    have hu' := hkq.comp (υ i).some hu
    rw [Category.id_comp] at hu'
    refine HigherAlgebra.Operads.isCocartesianEdge_comp q b _ hq' ?_
    rw [SSet.yonedaEquiv_symm_comp, show q.app (op ⦋1⦌) (c' i).edge = _ from hu'.trans hu.symm,
      ← SSet.yonedaEquiv_symm_comp]
    exact hb i
  have hkc := (Operad.isCocartesianEdge_iff_forall_ρ hinert hsegal
    (by intro i; exact ⟨some i, rfl, fun j hj ↦ hj⟩) hkp hc (fun i ↦ (υ i).some)).2 hc'
  have hki : Nonempty k.InvStruct := nonempty_invStruct_of_isCocartesianEdge k hkc
    ⟨(Edge.InvStruct.invStructId _).ofEq (hkp.trans (nerve.σ₀_mk₀_eq M).symm).symm⟩
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).2 hki
  exact (isCocartesianEdge_iff_of_compStruct σ he'.2).1
    (isCocartesianEdge_of_isIso_homMk q k)

/-- Apply HTT 2.4.4.3 over a simplex, testing actual postcomposition at every vertex that
can map to the source of the edge. Other fibers of the strict comparison are empty. -/
private theorem isCartesianEdge_of_postcompose_over_simplex {n : ℕ} {P : SSet.{u}}
    (p : P ⟶ Δ[n]) [InnerFibration p] {a b : P _⦋0⦌} (e : Edge a b)
    (H : letI : P.Quasicategory := quasicategory_of_innerFibration p
      ∀ x : P _⦋0⦌, (p.app (op ⦋0⦌) x) 0 ≤ (p.app (op ⦋0⦌) a) 0 →
        IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x e))) :
    HigherToposTheory.IsCartesianEdge p (SSet.yonedaEquiv.symm e.edge) := by
  let : P.Quasicategory := quasicategory_of_innerFibration p
  let f := SSet.yonedaEquiv.symm e.edge
  refine (isPCartesianEdge_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberComparison p f).2 ?_
  intro v
  obtain ⟨x, rfl⟩ := (SSet.yonedaEquiv (X := P) (n := ⦋0⦌)).symm.surjective v
  rw [SSet.yonedaEquiv_symm_zero]
  let v : (Δ[0] : SSet.{u}) ⟶ P := SSet.const x
  change HasSimplicialHomotopyInverse (cartesianEdgeFiberComparison p f v)
  have hv : SSet.yonedaEquiv (v ≫ p) 0 = (p.app (op ⦋0⦌) x) 0 := by
    change SSet.yonedaEquiv ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ P) ≫ p) 0 = _
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
  have hf₀ : SSet.yonedaEquiv (f ≫ p) 0 = (p.app (op ⦋0⦌) a) 0 := by
    rw [← yonedaEquiv_δ_one_comp, ← Category.assoc, e.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp, SSet.yonedaEquiv_const]
  by_cases hx : SSet.yonedaEquiv (v ≫ p) 0 ≤ SSet.yonedaEquiv (f ≫ p) 0
  · have hy : SSet.yonedaEquiv (v ≫ p) 0 ≤
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f ≫ p) 0 := by
      rw [yonedaEquiv_δ_zero_comp]
      exact hx.trans (stdSimplex.monotone_apply _ (by decide))
    have : IsIso (cartesianEdgeFiberSquareBottom p f v) :=
      isIso_of_isTerminal (isTerminalSimplicialOvercategoryFiberStdSimplex _ _ hx)
        (isTerminalSimplicialOvercategoryFiberStdSimplex _ _ hy) _
    have : IsIso (pullback.fst (cartesianEdgeFiberSquareRight p f v) (cartesianEdgeFiberSquareBottom p f v)) :=
      (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
    have := isIso_cartesianEdgeFiberPullbackComparison p f v
    have ht := (rightMappingSpacePostcompose_iff_cartesianEdgeFiberSquareTop x e).2 (H x (hv ▸ hf₀ ▸ hx))
    apply (hasSimplicialHomotopyInverse_comp_isIso_iff (cartesianEdgeFiberComparison p f v)
      (cartesianEdgeFiberPullbackComparison p f v ≫ pullback.fst _ _)).1
    rwa [cartesianEdgeFiberComparison_comp_pullbackComparison_assoc, pullback.lift_fst]
  · have hE := isEmpty_simplicialOvercategoryFiber_stdSimplex (f ≫ p) (v ≫ p) (lt_of_not_ge hx)
    have hS : IsEmpty ((simplicialOvercategoryFiber f v) _⦋0⦌) :=
      ⟨fun a ↦ hE.false ((cartesianEdgeFiberSquareLeft p f v).app _ a)⟩
    have hT : IsEmpty
        ((relativeSimplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2)) f p v) _⦋0⦌) :=
      ⟨fun a ↦ hE.false
        ((cartesianEdgeFiberPullbackComparison p f v ≫ pullback.snd _ _).app _ a)⟩
    have := isIso_of_isEmpty_zero (cartesianEdgeFiberComparison p f v) hS hT
    exact hasSimplicialHomotopyInverse_of_isIso _

/-- In the standard-simplex test, identify the two mapping spaces with their fixed-operation
summands in the original total space. -/
private theorem isIso_postcompose_of_mappingSpaceOver {B : Type u} [SmallCategory B]
    {C P : SSet.{u}} [C.Quasicategory] [P.Quasicategory] {n : ℕ}
    {q : C ⟶ nerve B} {p : P ⟶ Δ[n]} {a : P ⟶ C} {t : (Δ[n] : SSet.{u}) ⟶ nerve B}
    (pb : IsPullback a p q t) {x y z : P _⦋0⦌} {a₀ b₀ : B} {g : a₀ ⟶ b₀}
    (e : Edge y z) (he : HigherAlgebra.Quasicategory.EdgeOver q (e.map a) g)
    (hxy : (p.app (op ⦋0⦌) x) 0 ≤ (p.app (op ⦋0⦌) y) 0)
    (H : ∀ {L : B} (f : L ⟶ a₀), q.app (op ⦋0⦌) (a.app (op ⦋0⦌) x) = ComposableArrows.mk₀ L →
      HasSimplicialHomotopyInverse
        (HigherAlgebra.Quasicategory.mappingSpaceOverPostcompose (p := q) (f := f)
          (a.app (op ⦋0⦌) x) (e.map a) he rfl)) :
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x e)) := by
  let v (i : P _⦋0⦌) := p.app (op ⦋0⦌) i
  let w (i : P _⦋0⦌) := a.app (op ⦋0⦌) i
  have hbase (i : P _⦋0⦌) : t.app (op ⦋0⦌) (v i) = q.app (op ⦋0⦌) (w i) :=
    congrArg (fun f : P ⟶ nerve B ↦ f.app (op ⦋0⦌) i) pb.w.symm
  have hy : v y 0 ≤ v z 0 := by
    have h := stdSimplex.monotone_apply (p.app (op ⦋1⦌) e.edge) (show (0 : Fin 2) ≤ 1 by decide)
    have hs : (v y) 0 = p.app (op ⦋1⦌) e.edge 0 := by
      have h₀ := (congrArg (fun b ↦ p.app (op ⦋0⦌) b) e.src_eq.symm).trans
        (SSet.δ_naturality_apply p 1 e.edge)
      exact congrArg (fun s : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ s 0) h₀
    have ht : (v z) 0 = p.app (op ⦋1⦌) e.edge 1 := by
      have h₁ := (congrArg (fun b ↦ p.app (op ⦋0⦌) b) e.tgt_eq.symm).trans
        (SSet.δ_naturality_apply p 0 e.edge)
      exact congrArg (fun s : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ s 0) h₁
    rwa [hs, ht]
  have terminal (i j : P _⦋0⦌) (h : (v i) 0 ≤ (v j) 0) :
      IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace (v i) (v j)) := by
    have h' := LeanFormalizations.Quasicategories.isTerminal_rightMappingSpace_stdSimplex
      (i := stdSimplex.obj₀Equiv (v i)) (j := stdSimplex.obj₀Equiv (v j)) h
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
  have hT₁ := terminal x y hxy
  have hT₂ := terminal x z (hxy.trans hy)
  let e₁ := (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv (v x) (v y))
    (SSet.yonedaEquiv (hT₁.from (Δ[0] : SSet.{u})))
  let e₂ : Edge (v y) (v z) := e.map p
  obtain ⟨e₃, ⟨τ⟩⟩ := HigherAlgebra.Quasicategory.exists_compStruct e₁ e₂
  obtain ⟨L, hL⟩ := nerveEquiv.symm.surjective (q.app (op ⦋0⦌) (w x))
  let k₁ := (e₁.map t).ofEq (hbase x) (hbase y)
  let k₂ := (e₂.map t).ofEq (hbase y) (hbase z)
  let k₃ := (e₃.map t).ofEq (hbase x) (hbase z)
  obtain ⟨f, hf⟩ := HigherAlgebra.Quasicategory.exists_edgeOver (p := 𝟙 (nerve B)) k₁ hL.symm he.source
  have hk₂ : HigherAlgebra.Quasicategory.EdgeOver (𝟙 (nerve B)) k₂ g := by
    change t.app (op ⦋1⦌) (p.app (op ⦋1⦌) e.edge) = _
    exact (congrArg (fun h : P ⟶ nerve B ↦ h.app (op ⦋1⦌) e.edge) pb.w.symm).trans he
  have hk₁ : HigherAlgebra.Quasicategory.EdgeOver (𝟙 (nerve B)) k₁ f := hf
  let σ₀ := τ.map t
  have σ : Edge.CompStruct k₁ k₂ k₃ :=
    Edge.CompStruct.mk σ₀.simplex σ₀.d₂ σ₀.d₀ σ₀.d₁
  have hk₃ := hk₁.comp σ hk₂
  obtain ⟨ι₁, w₁, H₁⟩ := HigherAlgebra.Quasicategory.exists_isIso_mappingSpaceOver_of_isPullback
    pb x y f hT₁ (fun j ↦ by rw [edge_eq_of_isTerminal_mappingSpace hT₁ j e₁]; exact hk₁)
  obtain ⟨ι₂, w₂, H₂⟩ := HigherAlgebra.Quasicategory.exists_isIso_mappingSpaceOver_of_isPullback
    pb x z (f ≫ g) hT₂ (fun j ↦ by rw [edge_eq_of_isTerminal_mappingSpace hT₂ j e₃]; exact hk₃)
  let E := HigherAlgebra.Quasicategory.mappingSpaceOverPostcompose
    (p := q) (f := f) (w x) (e.map a) he rfl
  let K := toKanHomotopyCategory.{u}
  have : (LeanFormalizations.Quasicategories.rightMappingSpace (w x) (w z)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have h : Nonempty (SSet.Homotopy (ι₁ ≫ E) (rightMappingSpacePostcompose x e ≫ ι₂)) := by
    apply HigherAlgebra.SimplicialSet.nonempty_homotopy_of_comp_ι
    rw [Category.assoc, HigherAlgebra.Quasicategory.mappingSpaceOverPostcompose_ι, reassoc_of% w₁,
      Category.assoc, w₂]
    apply (HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).1
    rw [Functor.map_comp, Functor.map_comp]
    exact HigherToposTheory.rightMappingSpacePostcompose_naturality_in_homotopyCategory a x e
  have : IsIso (K.map E) := (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan E).2
    (H f hL.symm)
  rw [← isIso_comp_right_iff (K.map (rightMappingSpacePostcompose x e)) (K.map ι₂), ← Functor.map_comp,
    ← (HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 h, Functor.map_comp]
  infer_instance

/-- The ordinary-nerve form of HTT 2.4.4.3, with the exact fixed-operation
postcomposition maps as its premises. -/
private theorem isCartesianEdge_of_mappingSpaceOverPostcompose {B : Type u} [SmallCategory B]
    {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B} {M N : B} {y z : C _⦋0⦌}
    (e : Edge y z) {g : M ⟶ N} (he : HigherAlgebra.Quasicategory.EdgeOver q e g)
    (H : ∀ {L : B} {x : C _⦋0⦌} (f : L ⟶ M), q.app (op ⦋0⦌) x = ComposableArrows.mk₀ L →
      HasSimplicialHomotopyInverse
        (HigherAlgebra.Quasicategory.mappingSpaceOverPostcompose (p := q) (f := f) x e he rfl)) :
    HigherToposTheory.IsCartesianEdge q (SSet.yonedaEquiv.symm e.edge) := by
  have : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 ‹_›
  apply isCartesianEdge_of_forall_stdSimplex
  intro n t ht
  let a := pullback.fst q t
  let p := pullback.snd q t
  let pb : IsPullback a p q t := IsPullback.of_hasPullback q t
  have : InnerFibration p := (innerFibration_iff p).2
    (innerFibrations.of_isPullback pb (mem_innerFibrations q))
  let : (pullback q t).Quasicategory := quasicategory_of_innerFibration p
  let de := pullback.lift (SSet.yonedaEquiv.symm e.edge) (stdSimplexLastEdge n) ht.symm
  let e' := Edge.mk' (SSet.yonedaEquiv de)
  have hae : a.app (op ⦋1⦌) e'.edge = e.edge := by
    change a.app (op ⦋1⦌) (SSet.yonedaEquiv de) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have transport {y' z' : C _⦋0⦌} (d : Edge y' z') (hd : d.edge = e.edge)
      (hdg : HigherAlgebra.Quasicategory.EdgeOver q d g) {L : B} (f : L ⟶ M) {x : C _⦋0⦌}
      (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ L) :
      HasSimplicialHomotopyInverse
        (HigherAlgebra.Quasicategory.mappingSpaceOverPostcompose (p := q) (f := f) x d hdg rfl) := by
    have hy := d.src_eq.symm.trans ((congrArg (C.δ 1) hd).trans e.src_eq)
    have hz := d.tgt_eq.symm.trans ((congrArg (C.δ 0) hd).trans e.tgt_eq)
    subst y'
    subst z'
    obtain rfl : d = e := Edge.ext hd
    exact H f hx
  have he' : HigherAlgebra.Quasicategory.EdgeOver q (e'.map a) g :=
    (congrArg (q.app (op ⦋1⦌)) hae).trans he
  have hc := isCartesianEdge_of_postcompose_over_simplex p e' fun x hx ↦
    isIso_postcompose_of_mappingSpaceOver pb e' he' hx
      fun f hf ↦ transport (e'.map a) hae he' f hf
  simpa only [e', Edge.mk'_edge, Equiv.symm_apply_apply] using hc

/-- The converse for the precise precomposition maps appearing in the reviewed proposition. -/
private theorem isCocartesianEdge_of_modulePrecomposition
    {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B}
    {L M : B} {x y : C _⦋0⦌} {g : L ⟶ M} (e : Edge x y)
    (he : HigherAlgebra.Quasicategory.EdgeOver q e g)
    (H : letI : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
      ∀ {N : B} {z : C _⦋0⦌} (f : M ⟶ N), q.app (op ⦋0⦌) z = ComposableArrows.mk₀ N →
        ∃ γ : (moduleMappingSpace q z y f : SSet.{u}) ⟶ (moduleMappingSpace q z x (g ≫ f) : SSet.{u}),
          γ ≫ (moduleMappingSpace q z x (g ≫ f)).ι = (moduleMappingSpace q z y f).ι ≫
            rightMappingSpacePostcompose (opObjEquiv.symm z) (opEdge e) ∧ HasSimplicialHomotopyInverse γ) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let q' := oppositeNerveProjection q
  have he' : HigherAlgebra.Quasicategory.EdgeOver q' (opEdge e) g.op :=
    (edgeOver_oppositeNerveProjection q g _).2 (by rw [opEdge_edge, Equiv.apply_symm_apply]; exact he)
  have hc' := isCartesianEdge_of_mappingSpaceOverPostcompose (opEdge e) he' ?_
  · have hc : HigherToposTheory.IsCartesianEdge (opFunctor.map q) (SSet.yonedaEquiv.symm (opEdge e).edge) := by
      refine HigherToposTheory.isCartesianEdge_of_isPullback (q := 𝟙 C.op) (p := q')
        (g := (nerveOpIso B).inv) (IsPullback.of_horiz_isIso ⟨Category.id_comp _⟩) _ ?_
      rwa [Category.comp_id]
    have hop : SSet.yonedaEquiv.symm (opEdge e).edge =
        LeanFormalizations.Quasicategories.opEdgeMap (SSet.yonedaEquiv.symm e.edge) := by
      rw [← opEdgeMap_unopEdge_self (SSet.yonedaEquiv.symm (opEdge e).edge)]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [MarkedSSet.yonedaEquiv_unopEdge, Equiv.apply_symm_apply, opEdge_edge,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hop] at hc
    exact hc
  · intro N z f hz
    let z₀ := opObjEquiv z
    have hz₀ : q.app (op ⦋0⦌) z₀ = ComposableArrows.mk₀ N.unop := by
      let ν := (nerveOpIso B).app (op ⦋0⦌)
      have hv : ν.hom (ComposableArrows.mk₀ N) = opObjEquiv.symm (ComposableArrows.mk₀ N.unop) := by
        have h : opObjEquiv ((nerveOpIso B).hom.app (op ⦋0⦌) (ComposableArrows.mk₀ N)) =
            (ComposableArrows.mk₀ N.unop : ComposableArrows B 0) :=
          ComposableArrows.ext₀ (nerveOpIso_hom_app_obj B (ComposableArrows.mk₀ N) 0)
        exact (opObjEquiv (X := nerve B)).injective
          (h.trans ((opObjEquiv (X := nerve B) (n := op ⦋0⦌)).apply_symm_apply (ComposableArrows.mk₀ N.unop)).symm)
      apply opObjEquiv.symm.injective
      rw [← hv, ← hz]
      exact (ConcreteCategory.congr_hom ν.inv_hom_id _).symm
    have ht := H f.unop hz₀
    rw [moduleMappingSpace_eq, moduleMappingSpace_eq] at ht
    simp only [op_comp, Quiver.Hom.op_unop] at ht
    obtain ⟨γ, hγ, h⟩ := ht
    have hzZ : opObjEquiv.symm z₀ = z := Equiv.symm_apply_apply _ _
    revert γ hγ h
    rw [hzZ]
    intro γ hγ h
    have hEq : HigherAlgebra.Quasicategory.mappingSpaceOverPostcompose (p := q') (f := f)
        z (opEdge e) he' rfl = γ := by
      apply (cancel_mono (HigherAlgebra.Quasicategory.mappingSpaceOver q' z _ (f ≫ g.op)).ι).1
      rw [HigherAlgebra.Quasicategory.mappingSpaceOverPostcompose_ι]
      exact hγ.symm
    exact hEq.symm ▸ h

/-- Identify the operation underlying an inert lift in the total operad from uniqueness
of the colored operation with its given source and pointed map. -/
private theorem edgeOver_of_uniqueImage {B : Type u} [SmallCategory B]
    {C : SSet.{u}} {q : C ⟶ nerve B} (F : B ⥤ FinitePointed.{u})
    {S T : B} (f : S ⟶ T) {x y : C _⦋0⦌} {e : Edge x y}
    (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ S)
    (he : EdgeOver (q ≫ nerveMap F) e (F.map f))
    (uniq : ∀ {U : B} (g : S ⟶ U), ComposableArrows.mk₁ (F.map g) =
      ComposableArrows.mk₁ (F.map f) → ComposableArrows.mk₁ g = ComposableArrows.mk₁ f) :
    EdgeOver q e f := by
  obtain ⟨A, U, g, hg⟩ := ComposableArrows.mk₁_surjective (q.app (op ⦋1⦌) e.edge)
  have h : EdgeOver q e g := hg
  obtain rfl : A = S := congrArg (fun a : ComposableArrows B 0 ↦ a.obj 0) (h.source.symm.trans hx)
  apply hg.trans
  apply uniq g
  exact (nerveMap_app_mk₁ F g).symm.trans
    ((congrArg ((nerveMap F).app (op ⦋1⦌)) hg.symm).trans he)

/-- Lift a prescribed inert operation using the total operad, when the source
and the pointed map determine its image in the colored base. -/
private theorem exists_inertLift_of_uniqueImage {B : Type u} [SmallCategory B]
    {C : SSet.{u}} {q : C ⟶ nerve B} (F : B ⥤ FinitePointed.{u})
    (h : Operad.HasInertLifts (q ≫ nerveMap F))
    {S T : B} (f : S ⟶ T) (hf : FinitePointed.IsInert (F.map f))
    {x : C _⦋0⦌} (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ S)
    (uniq : ∀ {U : B} (g : S ⟶ U), ComposableArrows.mk₁ (F.map g) =
      ComposableArrows.mk₁ (F.map f) → ComposableArrows.mk₁ g = ComposableArrows.mk₁ f) :
    ∃ (y : C _⦋0⦌) (e : Edge x y), EdgeOver q e f ∧
      IsCocartesianEdge (q ≫ nerveMap F) (SSet.yonedaEquiv.symm e.edge) := by
  obtain ⟨y, e, he, hc⟩ := h _ _ (F.map f) hf x
    ((congrArg ((nerveMap F).app (op ⦋0⦌)) hx).trans (nerveMap_app_mk₀ F S))
  exact ⟨y, e, edgeOver_of_uniqueImage F f hx he uniq, hc⟩

/-- Assemble the prescribed objects over the colors of a given operation target.
The colored source is determined by its arity and its unary projections. -/
private theorem exists_object_over_of_projections {B : Type u} [SmallCategory B]
    {C : SSet.{u}} {q : C ⟶ nerve B} (F : B ⥤ FinitePointed.{u})
    (h : Operad.HasSegalObjects (q ≫ nerveMap F)) (T : B)
    (U : ULift.{u} (Fin (F.obj T).arity) → B)
    (hu : ∀ i, F.obj (U i) = FinitePointed.obj 1)
    (z : ULift.{u} (Fin (F.obj T).arity) → C _⦋0⦌)
    (hz : ∀ i, q.app (op ⦋0⦌) (z i) = ComposableArrows.mk₀ (U i))
    (determine : ∀ (S : B), F.obj S = F.obj T → (∀ i, ∃ g : S ⟶ U i,
      ComposableArrows.mk₁ (F.map g) = ComposableArrows.mk₁ (FinitePointed.ρ (F.obj T) i)) → S = T) :
    ∃ (y : C _⦋0⦌) (c : ∀ i, Edge y (z i)), q.app (op ⦋0⦌) y = ComposableArrows.mk₀ T ∧
      ∀ i, IsCocartesianLift (q ≫ nerveMap F) (c i) (FinitePointed.ρ (F.obj T) i) := by
  obtain ⟨y, c, hy, hc⟩ := h (F.obj T) z fun i ↦
    ((congrArg ((nerveMap F).app (op ⦋0⦌)) (hz i)).trans
      (nerveMap_app_mk₀ F (U i))).trans (congrArg ComposableArrows.mk₀ (hu i))
  obtain ⟨S, hS⟩ := ComposableArrows.mk₀_surjective (q.app (op ⦋0⦌) y)
  have hs : F.obj S = F.obj T := congrArg (fun a : ComposableArrows FinitePointed.{u} 0 ↦ a.obj 0)
    ((nerveMap_app_mk₀ F S).symm.trans ((congrArg ((nerveMap F).app (op ⦋0⦌)) hS.symm).trans hy))
  refine ⟨y, c, hS.trans (congrArg ComposableArrows.mk₀ (determine S hs ?_)), hc⟩
  intro i
  obtain ⟨g, hg⟩ := exists_edgeOver (c i) hS (hz i)
  exact ⟨g, (nerveMap_app_mk₁ F g).symm.trans
    ((congrArg ((nerveMap F).app (op ⦋1⦌)) hg.symm).trans (hc i).1)⟩

/-- Decompose the exact operation summand along the inert output projections.
The cone is a relative limit for both operads, hence also for the map between them. -/
private theorem mappingSpaceProduct_over_operation {B : Type u} [SmallCategory B]
    (F : B ⥤ FinitePointed.{u}) {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B}
    (hC : Operad.HasSegalMappingSpaces (q ≫ nerveMap.{u, u} F))
    (hB : Operad.HasSegalMappingSpaces (nerveMap.{u, u} F))
    {S T : B} (f : S ⟶ T) {x y : C _⦋0⦌}
    (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ S)
    (hy : q.app (op ⦋0⦌) y = ComposableArrows.mk₀ T)
    {U : ULift.{u} (Fin (F.obj T).arity) → B}
    {r : ∀ i, T ⟶ U i} {z : ∀ _ : ULift.{u} (Fin (F.obj T).arity), C _⦋0⦌}
    {c : ∀ i, Edge y (z i)} (hc : ∀ i, EdgeOver q (c i) (r i))
    (hcC : ∀ i, IsCocartesianLift (q ≫ nerveMap.{u, u} F) (c i) (FinitePointed.ρ (F.obj T) i))
    (hq : Operad.IsOperadMap (q ≫ nerveMap.{u, u} F) (nerveMap.{u, u} F) q) :
    IsMappingSpaceProduct q r f x y z c := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have iF : InnerFibration (nerveMap.{u, u} F) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
  have hcB (i) : IsCocartesianLift (nerveMap.{u, u} F) ((c i).map q) (FinitePointed.ρ (F.obj T) i) := by
    refine ⟨(hcC i).1, ?_⟩
    have hi := (hq.2 _ (Operad.isInertEdge_iff.2
      ⟨_, _, _, FinitePointed.isInert_ρ _ i, hcC i⟩)).2
    rw [SSet.yonedaEquiv_symm_comp] at hi
    exact hi
  obtain ⟨D, ⟨hD, hleg⟩, -⟩ := existsUnique_discreteCone y
    (fun i ↦ SSet.yonedaEquiv.symm (c i).edge)
    (fun i ↦ (c i).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
  have py : (q ≫ nerveMap.{u, u} F).app (op ⦋0⦌) y = ComposableArrows.mk₀ (F.obj T) :=
    (congrArg ((nerveMap.{u, u} F).app (op ⦋0⦌)) hy).trans (nerveMap_app_mk₀ F T)
  have base : HigherToposTheory.PointwiseKanExtension.IsRelativeLimitDiagram
      (nerveMap.{u, u} F) (D ≫ q) :=
    (isRelativeLimitDiagram_iff_isMappingSpaceProduct
      (x := q.app (op ⦋0⦌) y) (e := fun i ↦ (c i).map q)
      (by rw [← Category.assoc, hD, SSet.const_comp])
      (fun i ↦ by rw [← Category.assoc, hleg, SSet.yonedaEquiv_symm_comp]; rfl)
      (fun i ↦ (hcB i).1) py).2 fun a M g ha ↦ hB M _ g a _ ha py _ _ hcB
  refine (isRelativeLimitDiagram_iff_isMappingSpaceProduct hD hleg hc hy).1 ?_ x S f hx
  apply (isRelativeLimitDiagram_iff_comp q (nerveMap.{u, u} F) base).2
  exact (isRelativeLimitDiagram_iff_isMappingSpaceProduct hD hleg (fun i ↦ (hcC i).1) py).2
    fun a M g ha ↦ hC M _ g a y ha py z c hcC

section ProductTest

local notation "G" => toSimplicialGeometricHomotopyCategory
local notation "V" => HigherToposTheory.SimplicialMap.homotopyEnrichmentVertex

variable {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B}
  {L M N : B} {x y z : C _⦋0⦌} {e : Edge x y} {a : L ⟶ M}

private theorem comparison_interchange {P : B} {f : M ⟶ N} {r : N ⟶ P}
    {t : C _⦋0⦌} {c : Edge z t} (hc : EdgeOver q c r)
    {θ : (mappingSpaceOver q y z f : SSet.{u}) ⟶ (mappingSpaceOver q x z (a ≫ f) : SSet.{u})}
    {φ : (mappingSpaceOver q y t (f ≫ r) : SSet.{u}) ⟶ (mappingSpaceOver q x t (a ≫ f ≫ r) : SSet.{u})}
    (hθ : (G).map θ ≫ (G).map (mappingSpaceOver q x z (a ≫ f)).ι ≫
          (rightMappingSpaceHomotopyIso x z).hom =
        (G).map (mappingSpaceOver q y z f).ι ≫ (rightMappingSpaceHomotopyIso y z).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e) (V C z))
    (hφ : (G).map φ ≫ (G).map (mappingSpaceOver q x t (a ≫ f ≫ r)).ι ≫
          (rightMappingSpaceHomotopyIso x t).hom =
        (G).map (mappingSpaceOver q y t (f ≫ r)).ι ≫ (rightMappingSpaceHomotopyIso y t).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e) (V C t)) :
    Nonempty (SSet.Homotopy
      (mappingSpaceOverPostcompose y c hc rfl ≫ φ)
      (θ ≫ mappingSpaceOverPostcompose x c hc (Category.assoc a f r))) := by
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x t
  apply nonempty_homotopy_of_comp_ι
  rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization G,
    ← cancel_mono (rightMappingSpaceHomotopyIso x t).hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [hφ, ← (G).map_comp_assoc (mappingSpaceOverPostcompose y c hc rfl),
    mappingSpaceOverPostcompose_ι, Functor.map_comp, Category.assoc,
    rightMappingSpaceHomotopyIso_postcompose_assoc,
    ← (G).map_comp_assoc (mappingSpaceOverPostcompose x c hc (Category.assoc a f r)),
    mappingSpaceOverPostcompose_ι, Functor.map_comp, Category.assoc,
    rightMappingSpaceHomotopyIso_postcompose, reassoc_of% hθ]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (eHom_whisker_exchange _ _ _))

private theorem product_with_composites {J : Type u} {U : J → B}
    {r : ∀ i, N ⟶ U i} {t : J → C _⦋0⦌} {c : ∀ i, Edge z (t i)} {f : L ⟶ N}
    (hc : ∀ i, EdgeOver q (c i) (r i)) (h : IsMappingSpaceProduct q r f x z t c)
    (k : ∀ i, L ⟶ U i) (w : ∀ i, f ≫ r i = k i) :
    HasSimplicialHomotopyInverse (Pi.lift fun i ↦
      mappingSpaceOverPostcompose x (c i) (hc i) (w i)) := by
  obtain rfl : (fun i ↦ f ≫ r i) = k := funext w
  exact (isMappingSpaceProduct_iff hc).1 h

/-- It suffices to check the prescribed comparison separately at every unary output. -/
private theorem compares_of_products {J : Type u} {U : J → B} {r : ∀ i, N ⟶ U i}
    {t : J → C _⦋0⦌} {c : ∀ i, Edge z (t i)} {f : M ⟶ N}
    (he : EdgeOver q e a) (hc : ∀ i, EdgeOver q (c i) (r i))
    (hy : IsMappingSpaceProduct q r f y z t c) (hx : IsMappingSpaceProduct q r (a ≫ f) x z t c)
    (H : ∀ i, compares q (t i) e (f ≫ r i) (a ≫ f ≫ r i)) :
    compares q z e f (a ≫ f) := by
  obtain ⟨θ, hθ, hθ'⟩ := exists_ordinary_comparison he f z
  choose φ hφ hφ' using fun i ↦ exists_ordinary_comparison he (f ≫ r i) (t i)
  let A := Pi.lift fun i ↦ mappingSpaceOverPostcompose (f := f) y (c i) (hc i) rfl
  let D := Pi.lift fun i ↦ mappingSpaceOverPostcompose x (c i) (hc i) (Category.assoc a f (r i))
  have hA : HasSimplicialHomotopyInverse A := (isMappingSpaceProduct_iff hc).1 hy
  have hD : HasSimplicialHomotopyInverse D :=
    product_with_composites hc hx _ fun i ↦ Category.assoc a f (r i)
  have hπ := LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_piMap φ
    (fun i ↦ (hφ' i).1 (H i))
  have comm : Nonempty (SSet.Homotopy (A ≫ Limits.Pi.map φ) (θ ≫ D)) := by
    refine HigherAlgebra.SimplicialSet.nonempty_homotopy_pi fun i ↦ ?_
    rw [Category.assoc, Limits.Pi.map_π, Category.assoc]
    dsimp only [A, D]
    rw [Limits.Pi.lift_comp_π_assoc, Limits.Pi.lift_comp_π]
    exact comparison_interchange (e := e) (hc i) hθ (hφ i)
  have kan₁ : (∏ᶜ fun i ↦ (mappingSpaceOver q y (t i) (f ≫ r i) : SSet.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pi _ fun _ ↦ inferInstance
  have kan₂ : (∏ᶜ fun i ↦ (mappingSpaceOver q x (t i) (a ≫ f ≫ r i) : SSet.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pi _ fun _ ↦ inferInstance
  have iA := (isIso_toKanHomotopyCategory_map_iff_of_kan A).2 hA
  have iD := (isIso_toKanHomotopyCategory_map_iff_of_kan D).2 hD
  have iπ := (isIso_toKanHomotopyCategory_map_iff_of_kan (Limits.Pi.map φ)).2 hπ
  apply hθ'.2
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan,
    ← isIso_comp_right_iff _ (toKanHomotopyCategory.map D), ← Functor.map_comp,
    ← (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 comm, Functor.map_comp]
  infer_instance

end ProductTest

/-- Test a candidate coCartesian edge against operations with one output.
The relative product and the fixed-operation criterion handle all output arities. -/
private theorem isCocartesianEdge_of_unary_comparisons {B : Type u} [SmallCategory B]
    (F : B ⥤ FinitePointed.{u}) {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B}
    (hI : Operad.HasInertLifts (q ≫ nerveMap.{u, u} F))
    (hC : Operad.HasSegalMappingSpaces (q ≫ nerveMap.{u, u} F))
    (hB : Operad.HasSegalMappingSpaces (nerveMap.{u, u} F))
    (hq : Operad.IsOperadMap (q ≫ nerveMap.{u, u} F) (nerveMap.{u, u} F) q)
    {L M : B} {a : L ⟶ M} {x y : C _⦋0⦌} {e : Edge x y} (he : EdgeOver q e a)
    (H : ∀ {U : B} {t : C _⦋0⦌} (g : M ⟶ U), F.obj U = FinitePointed.obj 1 →
      q.app (op ⦋0⦌) t = ComposableArrows.mk₀ U → compares q t e g (a ≫ g)) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge) := by
  apply isCocartesianEdge_of_modulePrecomposition e he
  intro N z f hz
  have hp : (q ≫ nerveMap.{u, u} F).app (op ⦋0⦌) z = ComposableArrows.mk₀ (F.obj N) :=
    (congrArg ((nerveMap.{u, u} F).app (op ⦋0⦌)) hz).trans (nerveMap_app_mk₀ F N)
  choose t c hc using fun i ↦ hI _ _ _ (FinitePointed.isInert_ρ (F.obj N) i) z hp
  choose U hu using fun i ↦ ComposableArrows.mk₀_surjective (q.app (op ⦋0⦌) (t i))
  choose r hr using fun i ↦ exists_edgeOver (c i) hz (hu i)
  refine compares_of_products he hr
    (mappingSpaceProduct_over_operation F hC hB f he.target hz hr hc hq)
    (mappingSpaceProduct_over_operation F hC hB (a ≫ f) he.source hz hr hc hq) fun i ↦ ?_
  apply H (f ≫ r i) _ (hu i)
  have h : ComposableArrows.mk₀ (F.obj (U i)) = ComposableArrows.mk₀ (FinitePointed.obj 1) :=
    (nerveMap_app_mk₀ F (U i)).symm.trans
      ((congrArg ((nerveMap.{u, u} F).app (op ⦋0⦌)) (hu i).symm).trans (hc i).1.target)
  exact congrArg (fun d : ComposableArrows FinitePointed.{u} 0 ↦ d.obj 0) h

/-- Realize a family of unary operations simultaneously over the prescribed colored
operation. The triangles keep track of the chosen components, including for arity zero. -/
private theorem exists_operation_of_components {B : Type u} [SmallCategory B]
    (F : B ⥤ FinitePointed.{u}) {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B}
    (hC : Operad.HasSegalMappingSpaces (q ≫ nerveMap.{u, u} F))
    (hB : Operad.HasSegalMappingSpaces (nerveMap.{u, u} F))
    (hq : Operad.IsOperadMap (q ≫ nerveMap.{u, u} F) (nerveMap.{u, u} F) q)
    {S T : B} (f : S ⟶ T) {x : C _⦋0⦌}
    (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ S)
    {U : ULift.{u} (Fin (F.obj T).arity) → B}
    (r : ∀ i, T ⟶ U i) (hr : ∀ i, ComposableArrows.mk₁ (F.map (r i)) =
      ComposableArrows.mk₁ (FinitePointed.ρ (F.obj T) i))
    (uniq : ∀ i {V : B} (g : T ⟶ V), ComposableArrows.mk₁ (F.map g) =
      ComposableArrows.mk₁ (F.map (r i)) → ComposableArrows.mk₁ g = ComposableArrows.mk₁ (r i))
    {z : ULift.{u} (Fin (F.obj T).arity) → C _⦋0⦌}
    (d : ∀ i, Edge x (z i)) (hd : ∀ i, EdgeOver q (d i) (f ≫ r i))
    (assemble : ∃ (y : C _⦋0⦌) (c : ∀ i, Edge y (z i)), q.app (op ⦋0⦌) y = ComposableArrows.mk₀ T ∧
      ∀ i, IsCocartesianLift (q ≫ nerveMap.{u, u} F) (c i) (FinitePointed.ρ (F.obj T) i)) :
    ∃ (y : C _⦋0⦌) (e : Edge x y) (c : ∀ i, Edge y (z i)), EdgeOver q e f ∧
      ∀ i, EdgeOver q (c i) (r i) ∧
        IsCocartesianLift (q ≫ nerveMap.{u, u} F) (c i) (FinitePointed.ρ (F.obj T) i) ∧
        Nonempty (Edge.CompStruct e (c i) (d i)) := by
  obtain ⟨y, c, hy, hc⟩ := assemble
  have hcr (i) : EdgeOver q (c i) (r i) :=
    edgeOver_of_uniqueImage F (r i) hy (Eq.trans (hc i).1 (hr i).symm) (uniq i)
  obtain ⟨e, he, ht⟩ :=
    (mappingSpaceProduct_over_operation F hC hB f hx hy hcr hc hq).exists_edge d hd
  exact ⟨y, e, c, he, fun i ↦ ⟨hcr i, hc i, ht i⟩⟩

section Stages

variable {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
  (q : C ⟶ nerve B)

/-- The lifting obligation for one stage of an ordered operation. -/
private def liftsOperation {S T : B} (f : S ⟶ T) : Prop :=
  ∀ (x : C _⦋0⦌), q.app (op ⦋0⦌) x = ComposableArrows.mk₀ S →
    ∃ (y : C _⦋0⦌) (e : Edge x y), IsCocartesianLift q e f

/-- Compose the prefix contraction with the simultaneous actions. -/
private theorem liftsOperation.comp {S T U : B} {f : S ⟶ T} {g : T ⟶ U}
    (hf : liftsOperation q f) (hg : liftsOperation q g) : liftsOperation q (f ≫ g) := by
  have : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 inferInstance
  intro x hx
  obtain ⟨y, e, he, hc⟩ := hf x hx
  obtain ⟨z, d, hd, hd'⟩ := hg y he.target
  obtain ⟨k, ⟨σ⟩⟩ := exists_compStruct e d
  exact ⟨z, k, he.comp σ hd, (isCocartesianEdge_iff_of_compStruct σ hc).1 hd'⟩

/-- The base is an ordinary nerve, so it suffices to lift each ordered operation. -/
private theorem isCocartesianFibration_of_liftsOperation
    (h : ∀ {S T : B} (f : S ⟶ T), liftsOperation q f) : IsCocartesianFibration q := by
  refine (isCocartesianFibration_iff_exists_isCocartesianEdge _).2
    ⟨(innerFibration_nerve_iff_quasicategory q).2 inferInstance, fun g x hx ↦ ?_⟩
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective x
  obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
  obtain ⟨S, T, f, rfl⟩ := ComposableArrows.mk₁_surjective g
  have hx' : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ S :=
    SSet.yonedaEquiv.symm.injective (((SSet.yonedaEquiv_symm_comp _ _).symm.trans hx).trans
      (nerve.edgeMk f).δ_one_yonedaEquiv_symm)
  obtain ⟨y, e, he, hc⟩ := h f x hx'
  refine ⟨SSet.yonedaEquiv.symm e.edge, e.δ_one_yonedaEquiv_symm, ?_, hc⟩
  rw [SSet.yonedaEquiv_symm_comp]
  exact congrArg _ he

end Stages

/-- Route each input to its prescribed output slot of matching color.
The same routing works for a general family and for the two action shapes. -/
private theorem routeSlots {S T : FinitePointed.{u}} (f : S ⟶ T)
    (s : ULift.{u} (Fin S.arity) → Bool) (t : ULift.{u} (Fin T.arity) → Bool)
    (hs : ∀ i, s i = true → ∀ j, f.toFun (some i) = some j → t j = true)
    {n : ℕ} (b : FinitePointed.obj n ⟶ T)
    (p : ULift.{u} (Fin n) → ULift.{u} (Fin T.arity)) (c : ULift.{u} (Fin n) → Bool)
    (hb : ∀ k, b.toFun (some k) = some (p k))
    (slot : ∀ j d, (d = true → t j = true) → ∃ k, p k = j ∧ c k = d)
    (uniq : ∀ k l, p k = p l → c k = c l → k = l) :
    ∃ a : S ⟶ FinitePointed.obj n, a ≫ b = f ∧
      ∀ i k, a.toFun (some i) = some k ↔ f.toFun (some i) = some (p k) ∧ s i = c k := by
  choose u hu using slot
  let a : S ⟶ FinitePointed.obj n := ⟨fun x ↦ x.bind fun i ↦
    (f.toFun (some i)).pmap (fun j h ↦ u j (s i) (fun hi ↦ hs i hi j h))
      (fun _ h ↦ h), rfl⟩
  have ev (i j) (h : f.toFun (some i) = some j) :
      a.toFun (some i) = some (u j (s i) (fun hi ↦ hs i hi j h)) := by simp [a, h]
  have hn (i) (h : f.toFun (some i) = none) : a.toFun (some i) = none := by simp [a, h]
  refine ⟨a, ?_, fun i k ↦ ?_⟩
  · apply Pointed.Hom.ext
    funext x
    cases x with
    | none => exact b.map_point.trans f.map_point.symm
    | some i =>
      change b.toFun (a.toFun (some i)) = _
      cases h : f.toFun (some i) with
      | none => rw [hn i h]; exact b.map_point
      | some j => rw [ev i j h, hb, (hu _ _ _).1]
  · constructor
    · intro h
      cases h' : f.toFun (some i) with
      | none => rw [hn i h'] at h; cases h
      | some j =>
        obtain rfl := Option.some.inj ((ev i j h').symm.trans h)
        rw [(hu _ _ _).1, (hu _ _ _).2]
        exact ⟨rfl, rfl⟩
    · rintro ⟨h, hc⟩
      rw [ev i _ h]
      exact congrArg some (uniq _ _ (hu _ _ _).1 ((hu _ _ _).2.trans hc))

/-- Split each output into an algebra slot and, precisely for module outputs,
a module slot. An input sent to the basepoint stays discarded at the first step. -/
private theorem splitOutputs {S T : FinitePointed.{u}} (f : S ⟶ T)
    (s : ULift.{u} (Fin S.arity) → Bool) (t : ULift.{u} (Fin T.arity) → Bool)
    (hs : ∀ i, s i = true → ∀ j, f.toFun (some i) = some j → t j = true) :
    ∃ (n : ℕ) (a : S ⟶ FinitePointed.obj n) (b : FinitePointed.obj n ⟶ T)
      (p : ULift.{u} (Fin n) → ULift.{u} (Fin T.arity)) (c : ULift.{u} (Fin n) → Bool),
      a ≫ b = f ∧ (∀ k, b.toFun (some k) = some (p k)) ∧
      (∀ i k, a.toFun (some i) = some k ↔ f.toFun (some i) = some (p k) ∧ s i = c k) ∧
      (∀ k, c k = true → t (p k) = true) ∧
      (∀ j d, (d = true → t j = true) → ∃ k, p k = j ∧ c k = d) ∧
      (∀ k l, p k = p l → c k = c l → k = l) := by
  classical
  let J := {v : ULift.{u} (Fin T.arity) × Bool // v.2 = true → t v.1 = true}
  let n := Fintype.card J
  let e : J ≃ ULift.{u} (Fin n) := (Fintype.equivFin J).trans Equiv.ulift.symm
  let p (k) := (e.symm k).1.1
  let c (k) := (e.symm k).1.2
  let b : FinitePointed.obj n ⟶ T := ⟨fun x ↦ x.map p, rfl⟩
  have slot (j d) (hd : d = true → t j = true) : ∃ k, p k = j ∧ c k = d :=
    ⟨e ⟨(j, d), hd⟩, by simp [p], by simp [c]⟩
  have uniq (k l) (hp : p k = p l) (hc : c k = c l) : k = l :=
    e.symm.injective (Subtype.ext (Prod.ext hp hc))
  obtain ⟨a, eq, ha⟩ := routeSlots f s t hs b p c (fun _ ↦ rfl) slot uniq
  exact ⟨n, a, b, p, c, eq, fun _ ↦ rfl, ha, fun k ↦ (e.symm k).2, slot, uniq⟩

/-- In a fiber with the module input last, comparing colors first and using
the original order within each color recovers the original order. -/
private theorem moduleLastOrder {I : Type u} (s : I → Bool) (r : I → I → Prop)
    (anti : ∀ x y, r x y → r y x → x = y)
    (last : ∀ y, s y = true → ∀ x, r x y) (x y : I) :
    r x y ↔ s x ≤ s y ∧ (s x = s y → r x y) := by
  constructor
  · intro h
    refine ⟨?_, fun _ ↦ h⟩
    cases hx : s x with
    | false => exact Bool.false_le _
    | true =>
      obtain rfl := anti x y h (last x hx y)
      exact le_of_eq hx.symm
  · rintro ⟨h, hr⟩
    by_cases he : s x = s y
    · exact hr he
    · apply last y
      cases hy : s y with
      | true => rfl
      | false => exact False.elim (he (le_antisymm h (hy ▸ Bool.false_le _)))

/-- An algebra operation with all inputs in the algebra restriction has no
module output. Consequently the whole base simplex of the lifting problem
belongs to that restriction, and its coCartesian lift works in the total space. -/
private theorem algebraLift_total {A B : Type u} [SmallCategory A] [SmallCategory B]
    {C : SSet.{u}} {q : C ⟶ nerve B} (F : A ⥤ B) (G : B ⥤ A)
    (ret : nerveMap.{u, u} F ≫ nerveMap G = 𝟙 _)
    (closed : ∀ (X : A) (Y : B), (F.obj X ⟶ Y) → F.obj (G.obj Y) = Y)
    (arrows : ∀ (X Y : A) (g : F.obj X ⟶ F.obj Y), HEq (F.map (G.map g)) g)
    {P : SSet.{u}} {a : P ⟶ C} {b : P ⟶ nerve A}
    (pb : IsPullback a b q (nerveMap F))
    (e : (Δ[1] : SSet.{u}) ⟶ P) (he : IsCocartesianEdge b e) :
    IsCocartesianEdge q (e ≫ a) := by
  refine (HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2 ?_
  intro n d c sq h
  let l := LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} n
  let σ : ComposableArrows B (0 + n + 2) := SSet.yonedaEquiv c
  have h₀ : F.obj ((SSet.yonedaEquiv (e ≫ b) : ComposableArrows A 1).obj 0) = σ.obj 0 := by
    have w : (e ≫ b) ≫ nerveMap F = (l ≫ (horn (0 + n + 2) 0).ι) ≫ c := by
      rw [Category.assoc, ← pb.w, ← Category.assoc, ← h, Category.assoc, sq.w, Category.assoc]
    rw [LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι] at w
    have w' := congrArg SSet.yonedaEquiv w
    rw [SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_naturality] at w'
    exact congrArg (fun s : ComposableArrows B 1 ↦ s.obj 0) w'
  have obj (i) : F.obj (G.obj (σ.obj i)) = σ.obj i :=
    closed _ _ (eqToHom h₀ ≫ σ.map (homOfLE (Fin.zero_le i)))
  have map {X Y : B} {X' Y' : A} (u : F.obj X' = X) (v : F.obj Y' = Y)
      (g : X ⟶ Y) : HEq (F.map (G.map g)) g := by
    subst X Y
    exact arrows _ _ _
  have cw : (c ≫ nerveMap G) ≫ nerveMap F = c := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    exact Functor.hext obj fun i j g ↦ map (obj i) (obj j) (σ.map g)
  let d' := pb.lift d ((horn (0 + n + 2) 0).ι ≫ c ≫ nerveMap G)
    (by rw [sq.w, Category.assoc, cw])
  have sq' : CommSq d' (horn (0 + n + 2) 0).ι b (c ≫ nerveMap G) := ⟨pb.lift_snd ..⟩
  have hl : l ≫ d' = e := by
    apply pb.hom_ext
    · rw [Category.assoc, show d' ≫ a = d from pb.lift_fst ..]; exact h
    · have w : (l ≫ d') ≫ a = e ≫ a := by
        rw [Category.assoc, show d' ≫ a = d from pb.lift_fst ..]; exact h
      have t := congrArg (fun k ↦ k ≫ q ≫ nerveMap G) w
      simpa only [Category.assoc, ← Category.assoc a q, pb.w, ret, Category.comp_id] using t
  have := (HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).1 he n sq' hl
  refine CommSq.HasLift.mk' ⟨sq'.lift ≫ a, ?_, ?_⟩
  · rw [← Category.assoc, sq'.fac_left, show d' ≫ a = d from pb.lift_fst ..]
  · rw [Category.assoc, pb.w, ← Category.assoc, sq'.fac_right, cw]

/-- A different choice of the same inert projection preserves the coCartesian
property of the composite, even when the first edge is still being tested. -/
private theorem replace_projection {B : Type u} [SmallCategory B]
    {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B}
    {p : C ⟶ FinitePointed.nerve.{u}} {M N : FinitePointed.{u}} {r : M ⟶ N}
    {x y z z' : C _⦋0⦌} {e : Edge x y} {c : Edge y z} {c' : Edge y z'}
    {d : Edge x z} {d' : Edge x z'} (hc : IsCocartesianLift p c r)
    (hc' : IsCocartesianLift p c' r) (σ : Edge.CompStruct e c d) (τ : Edge.CompStruct e c' d')
    (hd : IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge)) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm d'.edge) := by
  have : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 inferInstance
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  obtain ⟨k, hI, ⟨υ⟩, _⟩ := exists_invStruct_of_isCocartesianEdge c c' hc.2 hc'.2
    (hc.1.trans hc'.1.symm)
  have : IsIso (homMk k) := (isIso_homMk_iff_nonempty_invStruct k).2 hI
  have h : Nonempty (Edge.CompStruct d k d') := by
    apply nonempty_compStruct_iff.2
    rw [← homMk_comp_homMk σ, Category.assoc, homMk_comp_homMk υ, homMk_comp_homMk τ]
  exact (isCocartesianEdge_iff_of_compStruct h.some hd).1 (isCocartesianEdge_of_isIso_homMk q k)

/-- Lift the inert-active factorization to the colored base, keeping the exact
ordered composite. This permits unused inputs in an operation to an algebra. -/
private theorem factor_algebra_inputs {B : Type u} [SmallCategory B]
    (F : B ⥤ FinitePointed.{u}) (h : Operad.HasInertLifts (nerveMap.{u, u} F))
    {S T : B} (f : S ⟶ T) :
    ∃ (R : B) (i : S ⟶ R) (a : R ⟶ T), FinitePointed.IsInert (F.map i) ∧
      (∀ k, (F.map a).toFun (some k) ≠ none) ∧ i ≫ a = f := by
  obtain ⟨M, j, g, hj, hg, w⟩ := FinitePointed.inert_active_factorization_system.1 _ _ (F.map f)
  obtain ⟨y, d, hd, hc⟩ := h _ _ j hj (ComposableArrows.mk₀ S) (nerveMap_app_mk₀ F S)
  obtain ⟨R, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨i, rfl⟩ := nerve.edgeMk_surjective d
  obtain ⟨e, he, ⟨τ⟩⟩ := exists_edge_of_compStruct hc (nerve.edgeMk f)
    ((nerve.nonempty_compStruct_iff j g (F.map f)).2 w).some hd (nerveMap_app_mk₁ F f)
  obtain ⟨a, rfl⟩ := nerve.edgeMk_surjective e
  refine ⟨R, i, a, ?_, ?_, (nerve.nonempty_compStruct_iff i a f).1 ⟨τ⟩⟩
  · have eq : ComposableArrows.mk₁ (F.map i) = ComposableArrows.mk₁ j :=
      (nerveMap_app_mk₁ F i).symm.trans hd
    have hm : F.obj R = M := congrArg (fun s : ComposableArrows FinitePointed.{u} 1 ↦ s.obj 1) eq
    subst M
    rw [mk₁_injective eq]
    exact hj
  · have eq : ComposableArrows.mk₁ (F.map a) = ComposableArrows.mk₁ g :=
      (nerveMap_app_mk₁ F a).symm.trans he
    have hm : F.obj R = M := congrArg (fun s : ComposableArrows FinitePointed.{u} 1 ↦ s.obj 0) eq
    subst M
    rw [mk₁_injective eq]
    intro k hk
    have hmem : some k ∈ g.toFun ⁻¹' ({none} : Set _) := hk
    change g.toFun ⁻¹' {none} = {none} at hg
    rw [hg] at hmem
    exact Option.some_ne_none k hmem

/-- Select any family of outputs on which the assembled operation has
coCartesian components. A lift of the selected operation suffices to recognize
the composite with the selection, including an empty family. -/
private theorem selected_outputs {B : Type u} [SmallCategory B]
    {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B}
    (F : B ⥤ FinitePointed.{u}) (hi : Operad.HasInertLifts (q ≫ nerveMap.{u, u} F))
    (hs : Operad.HasSegalMappingSpaces (q ≫ nerveMap.{u, u} F))
    (hq : Operad.IsOperadMap (q ≫ nerveMap.{u, u} F) (nerveMap.{u, u} F) q)
    {S T U : B} {f : S ⟶ T} {s : T ⟶ U} {x y v : C _⦋0⦌}
    {e : Edge x y} {u : Edge y v} {l : Edge x v} (τ : Edge.CompStruct e u l)
    (he : EdgeOver q e f) (hu : EdgeOver q u s)
    (hs' : FinitePointed.IsInert (F.map s))
    (hc : IsCocartesianEdge (q ≫ nerveMap.{u, u} F) (SSet.yonedaEquiv.symm u.edge))
    (lift : liftsOperation q (f ≫ s))
    (H : ∀ i j, (F.map s).toFun (some i) = some j →
      ∀ {w : C _⦋0⦌} (r : Edge y w) (d : Edge x w),
        IsCocartesianLift (q ≫ nerveMap.{u, u} F) r (FinitePointed.ρ (F.obj T) i) →
        Edge.CompStruct e r d → IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge)) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm l.edge) := by
  let p := q ≫ nerveMap.{u, u} F
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  have hp : EdgeOver p u (F.map s) :=
    (congrArg ((nerveMap F).app (op ⦋1⦌)) hu).trans (nerveMap_app_mk₁ F s)
  choose z c hcp using fun j ↦ hi _ _ (FinitePointed.ρ (F.obj U) j)
    (FinitePointed.isInert_ρ _ j) v hp.target
  choose d hd using fun j ↦ exists_compStruct l (c j)
  refine isCocartesianEdge_of_targetProjections hi hs l (he.comp τ hu) (lift x he.source)
    hp.target hcp (fun j ↦ ?_) (fun j ↦ (hd j).some) (fun j ↦ ?_)
  · exact (hq.2 _ (Operad.isInertEdge_iff.2
      ⟨_, _, _, FinitePointed.isInert_ρ _ j, hcp j⟩)).2
  · obtain ⟨i, hk, _⟩ := hs' j
    cases i with
    | none => exact False.elim (Option.some_ne_none j (hk.symm.trans (F.map s).map_point))
    | some i =>
      obtain ⟨r, ⟨σ⟩⟩ := exists_compStruct u (c j)
      refine H i j hk r (d j) ⟨?_, (isCocartesianEdge_iff_of_compStruct σ hc).1 (hcp j).2⟩ ?_
      · rw [← Operad.comp_ρ_eq hs' hk]
        exact hp.comp σ (hcp j).1
      · apply Nonempty.some
        apply nonempty_compStruct_iff.2
        rw [← homMk_comp_homMk σ, ← Category.assoc, homMk_comp_homMk τ, homMk_comp_homMk (hd j).some]

/-- Choose the first stage simultaneously from its algebra contractions and
untouched module projections. All choices of each output projection then
give coCartesian composites. -/
private theorem block_candidate {B : Type u} [SmallCategory B]
    (F : B ⥤ FinitePointed.{u}) {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B}
    {S T : B} (f : S ⟶ T) {x : C _⦋0⦌}
    (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ S)
    {U : ULift.{u} (Fin (F.obj T).arity) → B}
    (r : ∀ i, T ⟶ U i) (hr : ∀ i, ComposableArrows.mk₁ (F.map (r i)) =
      ComposableArrows.mk₁ (FinitePointed.ρ (F.obj T) i))
    (components : ∀ i, liftsOperation q (f ≫ r i))
    (assemble : ∀ {z : ULift.{u} (Fin (F.obj T).arity) → C _⦋0⦌} (d : ∀ i, Edge x (z i)),
      (∀ i, EdgeOver q (d i) (f ≫ r i)) →
      ∃ (y : C _⦋0⦌) (e : Edge x y) (c : ∀ i, Edge y (z i)), EdgeOver q e f ∧
        ∀ i, EdgeOver q (c i) (r i) ∧
          IsCocartesianEdge (q ≫ nerveMap.{u, u} F) (SSet.yonedaEquiv.symm (c i).edge) ∧
          Nonempty (Edge.CompStruct e (c i) (d i))) :
    ∃ (y : C _⦋0⦌) (e : Edge x y), EdgeOver q e f ∧
      ∀ i {w : C _⦋0⦌} (v : Edge y w) (l : Edge x w),
        IsCocartesianLift (q ≫ nerveMap.{u, u} F) v (FinitePointed.ρ (F.obj T) i) →
        Edge.CompStruct e v l → IsCocartesianEdge q (SSet.yonedaEquiv.symm l.edge) := by
  choose z d hd using fun i ↦ components i x hx
  obtain ⟨y, e, c, he, hc⟩ := assemble d fun i ↦ (hd i).1
  refine ⟨y, e, he, ?_⟩
  intro i w v l hv τ
  have hp : EdgeOver (q ≫ nerveMap.{u, u} F) (c i) (FinitePointed.ρ (F.obj T) i) :=
    (congrArg ((nerveMap F).app (op ⦋1⦌)) (hc i).1).trans
      ((nerveMap_app_mk₁ F (r i)).trans (hr i))
  exact replace_projection ⟨hp, (hc i).2.1⟩ hv (hc i).2.2.some τ (hd i).2

private theorem enumerate_last {I : Type u} [Finite I] (r : I → I → Prop)
    (hr : (∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
      (∀ x y, r x y → r y x → x = y) ∧ (∀ x y, r x y ∨ r y x))
    (m : I) (last : ∀ i, r i m) :
    ∃ (n : ℕ) (e : I ≃ Fin (n + 1)), e m = Fin.last n ∧
      ∀ i j, r i j ↔ e i ≤ e j := by
  let : LinearOrder I :=
    { le := r
      le_refl := hr.1
      le_trans := hr.2.1
      le_antisymm := hr.2.2.1
      le_total := hr.2.2.2
      toDecidableLE := Classical.decRel _ }
  let : Fintype I := Fintype.ofFinite _
  let : Nonempty I := ⟨m⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := I)).ne'
  let e : I ≃o Fin (n + 1) := (Fintype.orderIsoFinOfCardEq I hn).symm
  refine ⟨n, e.toEquiv, le_antisymm (Fin.le_last _) ?_, fun i j ↦ e.le_iff_le.symm⟩
  simpa using e.monotone (last (e.symm (Fin.last n)))

/-- Enumerate the ordered fiber of a module operation. Its last element is
the module input. Extending the enumeration by the basepoint gives the
inert selection used before the standard action, also for a nullary prefix. -/
private theorem enumerate_module {S : FinitePointed.{u}} (f : S ⟶ FinitePointed.obj 1)
    (s : ULift.{u} (Fin S.arity) → Bool) :
    let I := {i : ULift.{u} (Fin S.arity) // f.toFun (some i) = some ⟨0⟩}
    ∀ (r : I → I → Prop), ((∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
      (∀ x y, r x y → r y x → x = y) ∧ (∀ x y, r x y ∨ r y x)) →
      ∀ (m : I), s m.1 = true → (∀ i : I, i ≠ m → s i.1 = false) →
      (∀ i : I, r i m) →
      ∃ (n : ℕ) (a : S ⟶ FinitePointed.obj (n + 1)) (e : I ≃ Fin (n + 1)),
        (∀ i j, r i j ↔ e i ≤ e j) ∧
        FinitePointed.IsInert a ∧
        (∀ i : I, a.toFun (some i.1) = some ⟨e i⟩) ∧
        (∀ i, f.toFun (some i) = none → a.toFun (some i) = none) ∧
        (∀ i : I, s i.1 = decide ((e i).val = n)) := by
  classical
  intro I r hr m hm unique last
  obtain ⟨n, e, em, he⟩ := enumerate_last r hr m last
  let a : S ⟶ FinitePointed.obj (n + 1) := ⟨fun x ↦ x.bind fun i ↦
    if h : f.toFun (some i) = some ⟨0⟩ then some ⟨e ⟨i, h⟩⟩ else none, rfl⟩
  have ev (i : I) : a.toFun (some i.1) = some ⟨e i⟩ := by simp [a, i.2]
  refine ⟨n, a, e, he, ?_, ev, fun i h ↦ by simp [a, h], ?_⟩
  · rintro ⟨j⟩
    refine ⟨some (e.symm j).1, by dsimp only; rw [ev, e.apply_symm_apply], ?_⟩
    rintro (_ | i) hi
    · cases hi
    · by_cases h : f.toFun (some i) = some ⟨0⟩
      · let k : I := ⟨i, h⟩
        have he : e k = j := congrArg ULift.down (Option.some.inj ((ev k).symm.trans hi))
        rw [← he, e.symm_apply_apply]
      · simp [a, h] at hi
  · intro i
    by_cases h : i = m
    · subst i; simp [hm, em]
    · have hne : (e i).val ≠ n := fun he ↦ h (e.injective ((Fin.ext he).trans em.symm))
      simp [unique i h, hne]

/-- Recover the simplex in the algebra pullback from a coCartesian edge of
the total category over an algebra operation. -/
private theorem restricted_tensor {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) {C : SSet.{u}} {q : C ⟶ nerve B} {S T : A} (f : S ⟶ T)
    {x y : C _⦋0⦌} {e : Edge x y} (he : EdgeOver q e (F.map f))
    (hc : IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge)) :
    ∃ ea : (Δ[1] : SSet.{u}) ⟶ pullback q (nerveMap F),
      ea ≫ pullback.fst q (nerveMap F) = SSet.yonedaEquiv.symm e.edge ∧
      IsCocartesianEdge (pullback.snd q (nerveMap F)) ea := by
  have sq : IsPullback _ _ q (nerveMap F) := IsPullback.of_hasPullback _ _
  have h : SSet.yonedaEquiv.symm e.edge ≫ q =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ≫ nerveMap F := by
    exact (SSet.yonedaEquiv_symm_comp e.edge q).trans
      ((congrArg SSet.yonedaEquiv.symm (he.trans (nerveMap_app_mk₁ F f).symm)).trans
        (SSet.yonedaEquiv_symm_comp (ComposableArrows.mk₁ f) (nerveMap F)).symm)
  refine ⟨sq.lift _ _ h, sq.lift_fst .., ?_⟩
  rw [isCocartesianEdge_iff_shared]
  apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback sq
  rw [sq.lift_fst]
  exact (isCocartesianEdge_iff_shared _ _).1 hc

/-- Divide a prescribed operation by the chosen inert selection, retaining
a triangle and the precise operation on the remaining inputs. -/
private theorem factor_after_selection {B : Type u} [SmallCategory B]
    {C : SSet.{u}} {q : C ⟶ nerve B} {S T U : B} {s : S ⟶ T} (f : T ⟶ U)
    {x y z : C _⦋0⦌} {r : Edge x y} {d : Edge x z}
    (hr : IsCocartesianLift q r s) (hd : EdgeOver q d (s ≫ f)) :
    ∃ e : Edge y z, EdgeOver q e f ∧ Nonempty (Edge.CompStruct r e d) :=
  exists_edge_of_compStruct hr.2 d ((nerve.nonempty_compStruct_iff s f (s ≫ f)).2 rfl).some
    hr.1 hd

/-- The two colors of the action pair distinguish its two positions.
A color-preserving operation into the pair is therefore determined on
pointed sets by the inputs retained by the action. -/
private theorem pair_inputs {S : FinitePointed.{u}} (a b : S ⟶ FinitePointed.obj 2)
    (t : FinitePointed.obj.{u} 2 ⟶ FinitePointed.obj 1)
    (ht : ∀ i, t.toFun (some i) = some ⟨0⟩)
    (s : ULift.{u} (Fin S.arity) → Bool)
    (ha : ∀ i j, a.toFun (some i) = some j → s i = decide (j.down.val = 1))
    (hb : ∀ i j, b.toFun (some i) = some j → s i = decide (j.down.val = 1))
    (h : a ≫ t = b ≫ t) : a = b := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact a.map_point.trans b.map_point.symm
  | some i =>
    have w : t.toFun (a.toFun (some i)) = t.toFun (b.toFun (some i)) :=
      congrArg (fun r ↦ r.toFun (some i)) h
    cases hx : a.toFun (some i) <;> cases hy : b.toFun (some i)
    · rfl
    · rw [hx, hy, t.map_point, ht] at w; cases w
    · rw [hx, hy, t.map_point, ht] at w; cases w
    · rename_i j k
      have eq := (ha i j hx).symm.trans (hb i k hy)
      apply congrArg some
      apply ULift.down_injective
      rcases j with ⟨j⟩
      rcases k with ⟨k⟩
      change Fin 2 at j k
      fin_cases j <;> fin_cases k <;> first | rfl | cases eq

/-- Extend a coCartesian test from a selected family of outputs to any
coCartesian contraction of that family. -/
private theorem contract_selection {B : Type u} [SmallCategory B]
    {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B} {S T U : B} {s : S ⟶ T} (f : T ⟶ U)
    {x y v w : C _⦋0⦌} {e : Edge x y} {r : Edge y v} {d : Edge y w} {l : Edge x w}
    (hr : IsCocartesianLift q r s) (hd : IsCocartesianLift q d (s ≫ f))
    (τ : Edge.CompStruct e d l)
    (test : ∀ k : Edge x v, Edge.CompStruct e r k →
      IsCocartesianEdge q (SSet.yonedaEquiv.symm k.edge)) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm l.edge) := by
  have : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 inferInstance
  obtain ⟨a, _, ⟨σ⟩⟩ := factor_after_selection f hr hd.1
  obtain ⟨k, ⟨υ⟩⟩ := exists_compStruct e r
  have hl : Nonempty (Edge.CompStruct k a l) := by
    apply nonempty_compStruct_iff.2
    rw [← homMk_comp_homMk υ, Category.assoc, homMk_comp_homMk σ, homMk_comp_homMk τ]
  exact (isCocartesianEdge_iff_of_compStruct hl.some (test k υ)).1
    ((isCocartesianEdge_iff_of_compStruct σ hr.2).2 hd.2)

/-- After dividing by a coCartesian restriction, a coCartesian output
composite remains coCartesian. -/
private theorem cancel_selection {B : Type u} [SmallCategory B]
    {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B}
    {x y v w : C _⦋0⦌} {r : Edge x y} {e : Edge y v} {d : Edge x v}
    {c : Edge v w} {l : Edge x w} {k : Edge y w}
    (σ : Edge.CompStruct r e d) (τ : Edge.CompStruct d c l) (υ : Edge.CompStruct e c k)
    (hr : IsCocartesianEdge q (SSet.yonedaEquiv.symm r.edge))
    (hl : IsCocartesianEdge q (SSet.yonedaEquiv.symm l.edge)) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm k.edge) := by
  have : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 inferInstance
  have h : Nonempty (Edge.CompStruct r k l) := by
    apply nonempty_compStruct_iff.2
    rw [← homMk_comp_homMk υ, ← Category.assoc, homMk_comp_homMk σ, homMk_comp_homMk τ]
  exact (isCocartesianEdge_iff_of_compStruct h.some hr).2 hl

/-- A color-preserving operation followed by a module projection has
a singleton fiber. It is one of the projections tested by the block lift. -/
private theorem unary_projection {M : FinitePointed.{u}} (s : M ⟶ FinitePointed.obj 1)
    (hs : FinitePointed.IsInert s) : ∃ i, s = FinitePointed.ρ M i := by
  obtain ⟨i, hi⟩ := Operad.exists_comp_ρ_eq hs ⟨0⟩
  refine ⟨i, Eq.trans ?_ hi⟩
  apply Pointed.Hom.ext
  funext x
  change s.toFun x = (FinitePointed.ρ (FinitePointed.obj 1) ⟨0⟩).toFun (s.toFun x)
  cases s.toFun x with
  | none => rfl
  | some j =>
    obtain rfl : j = ⟨0⟩ := Subsingleton.elim _ _
    simp [FinitePointed.ρ]

/-- Paste both output triangles along a single contraction. -/
private theorem paste_projection {C : SSet.{u}} [C.Quasicategory]
    {x y v z : C _⦋0⦌} {e : Edge x y} {k : Edge y v} {l : Edge x v}
    {r : Edge v z} {d : Edge y z} (σ : Edge.CompStruct e k l) (τ : Edge.CompStruct k r d) :
    ∃ w : Edge x z, Nonempty (Edge.CompStruct e d w) ∧ Nonempty (Edge.CompStruct l r w) := by
  obtain ⟨w, ⟨υ⟩⟩ := exists_compStruct e d
  refine ⟨w, ⟨υ⟩, nonempty_compStruct_iff.2 ?_⟩
  rw [← homMk_comp_homMk σ, Category.assoc, homMk_comp_homMk τ, homMk_comp_homMk υ]

/-- A selected action has one input of each color. The color-preserving
factor before the unary action is therefore inert. -/
private theorem inert_action_pair {S : FinitePointed.{u}} (a : S ⟶ FinitePointed.obj 2)
    (t : FinitePointed.obj.{u} 2 ⟶ FinitePointed.obj 1)
    (ht : ∀ i, t.toFun (some i) = some ⟨0⟩)
    (s : ULift.{u} (Fin S.arity) → Bool)
    (ha : ∀ i j, a.toFun (some i) = some j → s i = decide (j.down.val = 1))
    (h : ∀ d, ∃! i, (a ≫ t).toFun (some i) = some ⟨0⟩ ∧ s i = d) :
    FinitePointed.IsInert a := by
  intro j
  obtain ⟨i, ⟨hi, hs⟩, hu⟩ := h (decide (j.down.val = 1))
  refine ⟨some i, ?_, ?_⟩
  · change t.toFun (a.toFun (some i)) = some ⟨0⟩ at hi
    cases he : a.toFun (some i) with
    | none => rw [he, t.map_point] at hi; cases hi
    | some k =>
      have hw := (ha i k he).symm.trans hs
      rcases j with ⟨j⟩
      rcases k with ⟨k⟩
      change Fin 2 at j k
      fin_cases j <;> fin_cases k <;> first | rfl | cases hw
  · rintro (_ | k) hk
    · exact False.elim (Option.some_ne_none j (hk.symm.trans a.map_point))
    · refine congrArg some (hu k ⟨?_, ha k j hk⟩)
      change t.toFun (a.toFun (some k)) = _
      rw [hk, ht]

set_option maxHeartbeats 3000000 in
/-- Higher Algebra, Proposition 4.2.1.26. The left-tensored criterion. -/
public theorem leftTensoredCriterion : HASpec.leftTensoredCriterion.{u} := by
  unfold HASpec.leftTensoredCriterion
  intro IsLinOrd LinOrd fiber compRel hasLift compLinOrd AssocObj toFP assocCat assocProj AssocNerve
    LMObj objA objM lmSeq isLMMor lmCat lmToAssoc lmProj assocToLM LMNerve lmMap assocInc isStdOrd
    isRhoSeqA isRhoSeqM isActSeq isDropM isMuA isTensorPrefix isDropFirst isIdActR inert ρ
    isInfinityOperad inertEdge isOperadMap isOperadFibration

  -- Construct the ordered operation witnesses in the criterion.
  let pointMap {m n : ℕ} (f : Fin m → Option (Fin n)) :
      FinitePointed.obj.{u} m ⟶ FinitePointed.obj n :=
    ⟨fun k ↦ k.bind (fun i ↦ (f i.down).map ULift.up), rfl⟩
  let ordered {S T : AssocObj} (f : toFP S ⟶ toFP T) : S ⟶ T :=
    ⟨f, fun _ ↦ ⟨fun a b ↦ a.1.down ≤ b.1.down,
      ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_trans,
        fun _ _ hab hba ↦ Subtype.ext (ULift.down_injective (le_antisymm hab hba)),
        fun a b ↦ le_total a.1.down b.1.down⟩⟩⟩
  let sequenceMap (n : ℕ) (B : LMObj) (f : toFP (lmSeq n).1 ⟶ toFP B.1)
      (hf : ∀ j, B.2 j = true ↔ f.toFun (some ⟨Fin.last n⟩) = some j) : lmSeq n ⟶ B :=
    ⟨ordered f, by
      have hlast (i : ULift.{u} (Fin (n + 1))) (hi : (lmSeq n).2 i = true) : i = ⟨Fin.last n⟩ :=
        ULift.down_injective (Fin.ext (of_decide_eq_true hi))
      refine ⟨fun i hi j hj ↦ (hf j).2 (hlast i hi ▸ hj), fun j hj ↦ ?_⟩
      let a : fiber f j := ⟨⟨Fin.last n⟩, (hf j).1 hj⟩
      refine ⟨a, decide_eq_true rfl, ?_, fun b ↦ Fin.le_last b.1.down⟩
      intro b hne
      cases h : (lmSeq n).2 b.1 with
      | false => rfl
      | true => exact False.elim (hne (Subtype.ext (hlast b.1 h)))⟩
  let projA (n : ℕ) (i : Fin n) : lmSeq n ⟶ objA :=
    sequenceMap n objA (pointMap fun k ↦ if k.val = i.val then some 0 else none) (by
      intro j
      have hne : n ≠ i.val := (Nat.ne_of_lt i.isLt).symm
      simp [pointMap, objA, Fin.val_last, hne])
  let projM (n : ℕ) : lmSeq n ⟶ objM :=
    sequenceMap n objM (pointMap fun k ↦ if k.val = n then some 0 else none) (by
      intro j
      have hj : j = ⟨0⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
      simp [pointMap, objM, Fin.val_last, hj])
  let act (n : ℕ) : lmSeq n ⟶ objM :=
    sequenceMap n objM (pointMap fun _ ↦ some 0) (by
      intro j
      have hj : j = ⟨0⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
      simp [pointMap, objM, hj])
  let drop (n : ℕ) : lmSeq n ⟶ assocToLM.obj ⟨n⟩ :=
    sequenceMap n _ (pointMap fun k ↦ if h : k.val < n then some ⟨k.val, h⟩ else none) (by
      intro j
      simp [pointMap, assocToLM, Fin.val_last])
  let mul (n : ℕ) : assocToLM.obj ⟨n⟩ ⟶ objA := assocToLM.map (ordered (pointMap fun _ ↦ some 0))
  let tensor (n : ℕ) : lmSeq n ⟶ lmSeq 1 :=
    sequenceMap n _ (pointMap fun k ↦ if k.val < n then some 0 else some 1) (by
      rintro ⟨j⟩
      fin_cases j <;> simp [lmSeq, pointMap, Fin.val_last])
  let dropLeft : lmSeq 2 ⟶ lmSeq 1 :=
    sequenceMap 2 _ (pointMap fun k ↦ if k.val = 0 then none else if k.val = 1 then some 0 else some 1) (by
      rintro ⟨j⟩
      fin_cases j <;> decide)
  let actRight : lmSeq 2 ⟶ lmSeq 1 :=
    sequenceMap 2 _ (pointMap fun k ↦ if k.val = 0 then some 0 else some 1) (by
      rintro ⟨j⟩
      fin_cases j <;> decide)
  have orderedEq {S T : LMObj} (a b : S ⟶ T) (h : a.1.1 = b.1.1)
      (hr : ∀ j (x y : fiber a.1.1 j) (x' y' : fiber b.1.1 j), x.1 = x'.1 → y.1 = y'.1 →
        ((a.1.2 j).1 x y ↔ (b.1.2 j).1 x' y')) : a = b := by
    rcases a with ⟨⟨a, r⟩, _⟩
    rcases b with ⟨⟨b, s⟩, _⟩
    change a = b at h
    subst b
    apply Subtype.ext
    change (⟨a, r⟩ : Σ α : toFP S.1 ⟶ toFP T.1, ∀ j, LinOrd (fiber α j)) = ⟨a, s⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext j
    apply Subtype.ext
    funext x y
    exact propext (hr j x y x y rfl rfl)

  -- An arbitrary module operation is a selection followed by the standard action.
  have normalize {T : LMObj} (g : T ⟶ objM) :
      ∃ (n : ℕ) (a : T ⟶ lmSeq n), inert (lmProj.map a) ∧ a ≫ act n = g := by
    obtain ⟨m, hm, ho, hl⟩ := g.2.2 ⟨0⟩ rfl
    obtain ⟨n, a, e, he, hi, ha, hn, hs⟩ :=
      HABook.enumerate_module g.1.1 T.2 (g.1.2 ⟨0⟩).1 (g.1.2 ⟨0⟩).2 m hm ho hl
    have pre {k} (i : fiber a k) : g.1.1.toFun (some i.1) = some ⟨0⟩ := by
      cases h : g.1.1.toFun (some i.1) with
      | none => exact False.elim (Option.some_ne_none k (i.2.symm.trans (hn _ h)))
      | some j => exact congrArg some (Subsingleton.elim _ _)
    have label {k} (i : fiber a k) : T.2 i.1 = (lmSeq n).2 k := by
      have hk : (⟨e ⟨i.1, pre i⟩⟩ : ULift.{u} (Fin (n+1))) = k :=
        Option.some.inj ((ha ⟨i.1, pre i⟩).symm.trans i.2)
      exact (hs ⟨i.1, pre i⟩).trans (congrArg (lmSeq n).2 hk)
    let A : T ⟶ lmSeq n := ⟨ordered a, by
      refine ⟨fun i h k hk ↦ (label ⟨i, hk⟩).symm.trans h, fun k hk ↦ ?_⟩
      obtain ⟨x, hx, _⟩ := hi k
      cases x with
      | none => exact False.elim (Option.some_ne_none k (hx.symm.trans a.map_point))
      | some i =>
        let y : fiber a k := ⟨i, hx⟩
        have eq (b : fiber a k) : b = y := Subtype.ext (Option.some.inj ((hi k).unique b.2 hx))
        exact ⟨y, (label y).trans hk, fun b hne ↦ False.elim (hne (eq b)),
          fun b ↦ by rw [eq b]⟩⟩
    refine ⟨n, A, hi, orderedEq _ _ ?_ ?_⟩
    · apply Pointed.Hom.ext
      funext x
      cases x with
      | none => exact (A ≫ act n).1.1.map_point.trans g.1.1.map_point.symm
      | some i =>
        change (act n).1.1.toFun (a.toFun (some i)) = _
        cases h : g.1.1.toFun (some i) with
        | none => rw [hn i h]; exact (act n).1.1.map_point
        | some j =>
          obtain rfl : j = ⟨0⟩ := Subsingleton.elim _ _
          rw [ha ⟨i, h⟩]; rfl
    · intro j x y v w hv hw
      obtain rfl : j = ⟨0⟩ := Subsingleton.elim _ _
      have hx : a.toFun (some x.1) = some ⟨e v⟩ := by rw [hv]; exact ha v
      have hy : a.toFun (some y.1) = some ⟨e w⟩ := by rw [hw]; exact ha w
      change compRel a (act n).1.1 A.1.2 (act n).1.2 _ x y ↔ (g.1.2 ⟨0⟩).1 v w
      rw [he]
      constructor
      · intro H
        exact (H ⟨⟨e v⟩, rfl⟩ ⟨⟨e w⟩, rfl⟩ hx hy).1
      · intro h k l hk hl
        refine ⟨?_, ?_⟩
        · change k.1.down ≤ l.1.down
          rw [Option.some.inj (hk.symm.trans hx), Option.some.inj (hl.symm.trans hy)]
          exact h
        · rintro rfl
          have heq : x.1 = y.1 := Option.some.inj ((hi k.1).unique hk hl)
          exact le_of_eq (congrArg ULift.down heq)
  have ordered_ext {A B : LMObj} (f g : A ⟶ B) (hf : isStdOrd f) (hg : isStdOrd g)
      (h : f.1.1 = g.1.1) : f = g := by
    rcases f with ⟨⟨f, rf⟩, hmf⟩
    rcases g with ⟨⟨g, rg⟩, hmg⟩
    change f = g at h
    subst g
    apply Subtype.ext
    change (⟨f, rf⟩ : Σ α : toFP A.1 ⟶ toFP B.1, ∀ j, LinOrd (fiber α j)) = ⟨f, rg⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext j
    apply Subtype.ext
    funext a b
    exact propext ((hf j a b).trans (hg j a b).symm)

  -- Separate each ordered fiber into its algebra prefix and its final module input.
  have factorWith {S T : LMObj} (f : S ⟶ T) (n : ℕ) (b : FinitePointed.obj n ⟶ toFP T.1)
      (p : ULift.{u} (Fin n) → ULift.{u} (Fin T.1.down)) (c : ULift.{u} (Fin n) → Bool)
      (hb : ∀ k, b.toFun (some k) = some (p k))
      (hc : ∀ k, c k = true → T.2 (p k) = true)
      (slot : ∀ j d, (d = true → T.2 j = true) → ∃ k, p k = j ∧ c k = d)
      (uniq : ∀ k l, p k = p l → c k = c l → k = l) :
      let R : LMObj := ⟨⟨n⟩, c⟩
      ∃ (A : S ⟶ R) (B : R ⟶ T), A ≫ B = f ∧
        (∀ i k, A.1.1.toFun (some i) = some k → S.2 i = R.2 k) ∧
        B.1.1 = b ∧ (∀ j x y, (B.1.2 j).1 x y ↔ c x.1 ≤ c y.1) ∧
        (∀ j, ∃! k, B.1.1.toFun (some k) = some j ∧ R.2 k = false) := by
    intro R
    rcases f with ⟨⟨f, r⟩, h⟩
    obtain ⟨a, eq, ha⟩ := HABook.routeSlots f S.2 T.2 h.1 b p c hb slot uniq
    subst f
    have hp {j} (k : fiber b j) : p k.1 = j := Option.some.inj ((hb k.1).symm.trans k.2)
    let incl (k) (i : fiber a k) : fiber (a ≫ b) (p k) := ⟨i.1, ((ha i.1 k).1 i.2).1⟩
    let ra (k) : LinOrd (fiber a k) :=
      ⟨fun x y ↦ (r (p k)).1 (incl k x) (incl k y),
       fun _ ↦ (r _).2.1 _, fun _ _ _ ↦ (r _).2.2.1 _ _ _,
       fun _ _ h₁ h₂ ↦ Subtype.ext (congrArg (fun i : fiber (a ≫ b) (p k) ↦ i.1) ((r _).2.2.2.1 _ _ h₁ h₂)),
       fun _ _ ↦ (r _).2.2.2.2 _ _⟩
    let rb (j) : LinOrd (fiber b j) :=
      ⟨fun x y ↦ c x.1 ≤ c y.1, fun _ ↦ le_rfl, fun _ _ _ ↦ le_trans,
        fun x y h₁ h₂ ↦ Subtype.ext (uniq _ _ ((hp x).trans (hp y).symm) (le_antisymm h₁ h₂)),
        fun x y ↦ le_total _ _⟩
    have last {j} (y : fiber (a ≫ b) j) (hy : S.2 y.1 = true) :
        ∀ x, (r j).1 x y := by
      obtain ⟨z, _, hz, hm⟩ := h.2 j (h.1 y.1 hy j y.2)
      obtain rfl : y = z := by
        by_contra hne
        exact Bool.false_ne_true ((hz y hne).symm.trans hy)
      exact hm
    let A : S ⟶ R := ⟨⟨a, ra⟩, by
      refine ⟨fun i hi k hik ↦ (((ha i k).1 hik).2).symm.trans hi, fun k hk ↦ ?_⟩
      obtain ⟨z, hz, ho, hm⟩ := h.2 (p k) (hc k hk)
      let y : fiber a k := ⟨z.1, (ha z.1 k).2 ⟨z.2, hz.trans hk.symm⟩⟩
      refine ⟨y, hz, fun x hne ↦ ho (incl k x) ?_, fun x ↦ hm (incl k x)⟩
      exact fun he ↦ hne (Subtype.ext (congrArg (fun i : fiber (a ≫ b) (p k) ↦ i.1) he))⟩
    let B : R ⟶ T := ⟨⟨b, rb⟩, by
      refine ⟨fun k hk j hj ↦ (hp (j := j) ⟨k, hj⟩ : p k = j) ▸ hc k hk, fun j hj ↦ ?_⟩
      obtain ⟨k, hk, hck⟩ := slot j true (fun _ ↦ hj)
      let y : fiber b j := ⟨k, (hb k).trans (congrArg some hk)⟩
      refine ⟨y, hck, fun x hne ↦ ?_, fun x ↦ ?_⟩
      · change c x.1 = false
        cases hx : c x.1 with
        | false => rfl
        | true => exact False.elim (hne (Subtype.ext (uniq _ _ ((hp x).trans hk.symm)
            (hx.trans hck.symm))))
      · change c x.1 ≤ c k
        rw [hck]; exact Bool.le_true _⟩
    refine ⟨A, B, ?_, fun i k hi ↦ ((ha i k).1 hi).2, rfl, fun _ _ _ ↦ Iff.rfl, fun j ↦ ?_⟩
    · apply Subtype.ext
      change (⟨a ≫ b, compLinOrd a b ra rb⟩ :
        Σ α : toFP S.1 ⟶ toFP T.1, ∀ j, LinOrd (fiber α j)) = ⟨a ≫ b, r⟩
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext j
      apply Subtype.ext
      funext x y
      apply propext
      rw [HABook.moduleLastOrder (fun i ↦ S.2 i.1) (r j).1 (r j).2.2.2.1 last x y]
      constructor
      · intro hxy
        obtain ⟨k, hk⟩ := hasLift a b x
        obtain ⟨l, hl⟩ := hasLift a b y
        have h₁ := ((ha x.1 k.1).1 hk).2
        have h₂ := ((ha y.1 l.1).1 hl).2
        rw [h₁, h₂]
        refine ⟨(hxy k l hk hl).1, fun he ↦ ?_⟩
        obtain rfl : k = l := Subtype.ext (uniq _ _ ((hp k).trans (hp l).symm) he)
        rcases k with ⟨k, hbk⟩
        obtain rfl : p k = j := Option.some.inj ((hb k).symm.trans hbk)
        exact (hxy ⟨k, hbk⟩ ⟨k, hbk⟩ hk hl).2 rfl
      · rintro ⟨hxy, hs⟩ k l hk hl
        rw [((ha x.1 k.1).1 hk).2, ((ha y.1 l.1).1 hl).2] at hxy hs
        refine ⟨hxy, ?_⟩
        rintro rfl
        rcases k with ⟨k, hbk⟩
        obtain rfl : p k = j := Option.some.inj ((hb k).symm.trans hbk)
        exact hs rfl
    · obtain ⟨k, hk, hck⟩ := slot j false (by simp)
      refine ⟨k, ⟨(hb k).trans (congrArg some hk), hck⟩, ?_⟩
      rintro l ⟨hl, hcl⟩
      exact uniq l k ((hp (j := j) ⟨l, hl⟩).trans hk.symm) (hcl.trans hck.symm)
  have factor {S T : LMObj} (f : S ⟶ T) :
      ∃ (R : LMObj) (a : S ⟶ R) (b : R ⟶ T), a ≫ b = f ∧
        (∀ i k, a.1.1.toFun (some i) = some k → S.2 i = R.2 k) ∧
        (∀ j, ∃! k, b.1.1.toFun (some k) = some j ∧ R.2 k = false) := by
    obtain ⟨n, _, b, p, c, _, hb, _, hc, slot, uniq⟩ := HABook.splitOutputs f.1.1 S.2 T.2 f.2.1
    obtain ⟨A, B, eq, ha, _, _, hB⟩ := factorWith f n b p c hb hc slot uniq
    exact ⟨_, A, B, eq, ha, hB⟩
  have fixedFactor {S T : LMObj} (f : S ⟶ T) (n : ℕ) (b : lmSeq n ⟶ T)
      (p : ULift.{u} (Fin (n+1)) → ULift.{u} (Fin T.1.down))
      (hb : ∀ k, b.1.1.toFun (some k) = some (p k))
      (slot : ∀ j d, (d = true → T.2 j = true) → ∃ k, p k = j ∧ (lmSeq n).2 k = d)
      (ord : ∀ k l, p k = p l → ((lmSeq n).2 k ≤ (lmSeq n).2 l ↔ k.down ≤ l.down))
      (std : isStdOrd b) :
      ∃ a : S ⟶ lmSeq n, a ≫ b = f ∧
        ∀ i k, a.1.1.toFun (some i) = some k → S.2 i = (lmSeq n).2 k := by
    have unique (k l) (h : p k = p l) (hc : (lmSeq n).2 k = (lmSeq n).2 l) : k = l :=
      ULift.down_injective (le_antisymm ((ord k l h).1 (le_of_eq hc))
        ((ord l k h.symm).1 (le_of_eq hc.symm)))
    obtain ⟨A, B, eq, ha, hB, horder, _⟩ := factorWith f (n+1) b.1.1 p (lmSeq n).2 hb
      (fun k hk ↦ b.2.1 k hk _ (hb k)) slot unique
    have eq' : B = b := by
      refine ordered_ext _ _ ?_ std hB
      intro j x y
      have hp (k : fiber B.1.1 j) : p k.1 = j :=
        Option.some.inj ((hb k.1).symm.trans ((congrArg (fun g ↦ g.toFun (some k.1)) hB.symm).trans k.2))
      exact (horder j x y).trans (ord x.1 y.1 ((hp x).trans (hp y).symm))
    exact ⟨A, eq' ▸ eq, ha⟩
  have unaryFactor {S : LMObj} (f : S ⟶ objM) :
      ∃ a : S ⟶ lmSeq 1, a ≫ act 1 = f ∧
        ∀ i k, a.1.1.toFun (some i) = some k → S.2 i = (lmSeq 1).2 k := by
    exact fixedFactor f 1 (act 1) (fun _ ↦ ⟨0⟩) (fun _ ↦ rfl)
      (by decide) (by decide) (fun _ _ _ ↦ Iff.rfl)
  have binaryFactor {S : LMObj} (f : S ⟶ lmSeq 1) :
      ∃ a : S ⟶ lmSeq 2, a ≫ actRight = f ∧
        ∀ i k, a.1.1.toFun (some i) = some k → S.2 i = (lmSeq 2).2 k := by
    exact fixedFactor f 2 actRight (fun k ↦ if k.down.val = 0 then ⟨0⟩ else ⟨1⟩)
      (by decide) (by decide) (by decide) (fun _ _ _ ↦ Iff.rfl)
  have ordered_comp {A B D : LMObj} (f : A ⟶ B) (g : B ⟶ D)
      (hf : isStdOrd f) (hg : isStdOrd g)
      (hmon : ∀ (a b : ULift.{u} (Fin A.1.down)) (ja jb : ULift.{u} (Fin B.1.down)),
        f.1.1.toFun (some a) = some ja → f.1.1.toFun (some b) = some jb →
        a.down ≤ b.down → ja.down ≤ jb.down) : isStdOrd (f ≫ g) := by
    intro j a b
    change compRel f.1.1 g.1.1 f.1.2 g.1.2 j a b ↔ _
    constructor
    · intro hab
      obtain ⟨ja, ha⟩ := hasLift f.1.1 g.1.1 a
      obtain ⟨jb, hb⟩ := hasLift f.1.1 g.1.1 b
      refine le_of_not_gt fun hn ↦ ?_
      have h₁ := (hg j ja jb).1 (hab ja jb ha hb).1
      have h₂ := hmon _ _ _ _ hb ha (le_of_lt hn)
      have hj : ja = jb := Subtype.ext (ULift.down_injective (le_antisymm h₁ h₂))
      exact (not_le_of_gt hn) ((hf jb.1 _ _).1 ((hab ja jb ha hb).2 hj))
    · intro hab ja jb ha hb
      exact ⟨(hg j ja jb).2 (hmon _ _ _ _ ha hb hab), fun h ↦ (hf jb.1 _ _).2 hab⟩
  have hcomp : actRight ≫ act 1 = act 2 := by
    refine ordered_ext _ _ (ordered_comp _ _ (fun _ _ _ ↦ Iff.rfl) (fun _ _ _ ↦ Iff.rfl) ?_)
      (fun _ _ _ ↦ Iff.rfl) ?_
    · intro a b ja jb ha hb hab
      have value (i : ULift.{u} (Fin 3)) (j : ULift.{u} (Fin 2))
          (h : actRight.1.1.toFun (some i) = some j) : j.down.val = if i.down.val = 0 then 0 else 1 := by
        change (if i.down.val = 0 then some (0 : Fin 2) else some 1).map ULift.up = some j at h
        split_ifs at h ⊢ <;> cases h <;> rfl
      change ja.down.val ≤ jb.down.val
      rw [value a ja ha, value b jb hb]
      change a.down.val ≤ b.down.val at hab
      split_ifs <;> omega
    · apply Pointed.Hom.ext
      funext x
      cases x with
      | none => rfl
      | some k =>
        change (Option.bind ((if k.down.val = 0 then some (0 : Fin 2) else some 1).map ULift.up)
          (fun _ ↦ some (ULift.up.{u} (0 : Fin 1)))) = some (ULift.up.{u} (0 : Fin 1))
        split_ifs <;> rfl
  have hTensorComp (n : ℕ) : tensor n ≫ act 1 = act n := by
    refine ordered_ext _ _ (ordered_comp _ _ (fun _ _ _ ↦ Iff.rfl) (fun _ _ _ ↦ Iff.rfl) ?_)
      (fun _ _ _ ↦ Iff.rfl) ?_
    · intro a b ja jb ha hb hab
      have value (i : ULift.{u} (Fin (n + 1))) (j : ULift.{u} (Fin 2))
          (h : (tensor n).1.1.toFun (some i) = some j) : j.down.val = if i.down.val < n then 0 else 1 := by
        change (if i.down.val < n then some (0 : Fin 2) else some 1).map ULift.up = some j at h
        split_ifs at h ⊢ <;> cases h <;> rfl
      change ja.down.val ≤ jb.down.val
      rw [value a ja ha, value b jb hb]
      change a.down.val ≤ b.down.val at hab
      split_ifs <;> omega
    · apply Pointed.Hom.ext
      funext x
      cases x with
      | none => rfl
      | some k =>
        change (Option.bind ((if k.down.val < n then some (0 : Fin 2) else some 1).map ULift.up)
          (fun _ ↦ some (ULift.up.{u} (0 : Fin 1)))) = some (ULift.up.{u} (0 : Fin 1))
        split_ifs <;> rfl
  let sameColor {S T : LMObj} (a : S ⟶ T) := ∀ i k, a.1.1.toFun (some i) = some k → S.2 i = T.2 k
  have colorComp {S T U : LMObj} {a : S ⟶ T} {b : T ⟶ U} (ha : sameColor a)
      (hb : sameColor b) : sameColor (a ≫ b) := by
    intro i k hik
    change b.1.1.toFun (a.1.1.toFun (some i)) = some k at hik
    cases h : a.1.1.toFun (some i) with
    | none => rw [h, b.1.1.map_point] at hik; cases hik
    | some j => rw [h] at hik; exact (ha i j h).trans (hb j k hik)
  have inertColor {S T : LMObj} {a : S ⟶ T} (ha : inert (lmProj.map a)) : sameColor a := by
    intro i k hik
    apply Bool.eq_iff_iff.mpr
    refine ⟨fun h ↦ a.2.1 i h k hik, fun h ↦ ?_⟩
    obtain ⟨j, hj, _⟩ := a.2.2 k h
    exact (Option.some.inj ((ha k).unique j.2 hik) : j.1 = i) ▸ hj
  have tensorColor (n : ℕ) : sameColor (tensor n) := by
    rintro ⟨i⟩ j h
    change (if i.val < n then some (0 : Fin 2) else some 1).map ULift.up = some j at h
    change decide (i.val = n) = decide (j.down.val = 1)
    have hle : i.val < n + 1 := i.isLt
    split_ifs at h with h'
    · cases h; simp [Nat.ne_of_lt h']
    · cases h; simp [show i.val = n by omega]; rfl
  have cancelAction {S : LMObj} (a b : S ⟶ lmSeq 1) (ha : sameColor a) (hb : sameColor b)
      (h : a ≫ act 1 = b ≫ act 1) : a = b := by
    have point := HABook.pair_inputs a.1.1 b.1.1 (act 1).1.1 (fun _ ↦ rfl) S.2 ha hb
      (congrArg (fun v ↦ v.1.1) h)
    have rel (f : S ⟶ lmSeq 1) (j) (x y : fiber f.1.1 j) :
        (f.1.2 j).1 x y ↔ ((f ≫ act 1).1.2 ⟨0⟩).1
          ⟨x.1, by change (act 1).1.1.toFun (f.1.1.toFun _) = _; rw [x.2]; rfl⟩
          ⟨y.1, by change (act 1).1.1.toFun (f.1.1.toFun _) = _; rw [y.2]; rfl⟩ := by
      constructor
      · intro hxy k l hk hl
        obtain rfl : j = k.1 := Option.some.inj (x.2.symm.trans hk)
        obtain rfl : k = l := Subtype.ext (Option.some.inj (y.2.symm.trans hl))
        exact ⟨le_rfl, fun _ ↦ hxy⟩
      · exact fun hxy ↦ (hxy ⟨j, rfl⟩ ⟨j, rfl⟩ x.2 y.2).2 rfl
    have transport {u v : S ⟶ objM} (w : u = v)
        (x y : fiber u.1.1 ⟨0⟩) (z t : fiber v.1.1 ⟨0⟩) (hx : x.1 = z.1) (hy : y.1 = t.1) :
        (u.1.2 ⟨0⟩).1 x y ↔ (v.1.2 ⟨0⟩).1 z t := by
      subst v
      obtain rfl : x = z := Subtype.ext hx
      obtain rfl : y = t := Subtype.ext hy
      rfl
    refine orderedEq a b point ?_
    intro j x y z t hx hy
    exact (rel a j x y).trans ((transport h _ _ _ _ hx hy).trans (rel b j z t).symm)
  have normalizePair {S : LMObj} (b : S ⟶ lmSeq 1) (hb : sameColor b) :
      ∃ (n : ℕ) (s : S ⟶ lmSeq n), inert (lmProj.map s) ∧ s ≫ tensor n = b := by
    obtain ⟨n, s, hs, eq⟩ := normalize (b ≫ act 1)
    refine ⟨n, s, hs, cancelAction _ _ (colorComp (inertColor hs) (tensorColor n)) hb ?_⟩
    rw [Category.assoc, hTensorComp, eq]
  have hprojA (n : ℕ) (i : Fin n) : lmProj.map (projA n i) =
      FinitePointed.ρ (toFP (lmSeq n).1) ⟨i.castSucc⟩ := by
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some k =>
      change (if k.down.val = i.val then some (0 : Fin 1) else none).map ULift.up =
        if some k = some (ULift.up.{u} i.castSucc) then some ⟨0⟩ else none
      have key : some k = some (ULift.up.{u} i.castSucc) ↔ k.down.val = i.val :=
        ⟨fun h ↦ by
          have hh : k = ULift.up.{u} i.castSucc := Option.some.inj h
          calc
            k.down.val = (i.castSucc : Fin (n + 1)).val :=
              congrArg (fun a : ULift.{u} (Fin (n + 1)) ↦ a.down.val) hh
            _ = i.val := rfl,
          fun h ↦ congrArg some (ULift.down_injective (Fin.ext h))⟩
      by_cases h : k.down.val = i.val
      · simp [h, key.2 h]
      · rw [ite_eq_right h, ite_eq_right (fun w ↦ h (key.1 w))]
        rfl
  have hprojM (n : ℕ) : lmProj.map (projM n) = FinitePointed.ρ (toFP (lmSeq n).1) ⟨Fin.last n⟩ := by
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some k =>
      change (if k.down.val = n then some (0 : Fin 1) else none).map ULift.up =
        if some k = some (ULift.up.{u} (Fin.last n)) then some ⟨0⟩ else none
      have key : some k = some (ULift.up.{u} (Fin.last n)) ↔ k.down.val = n :=
        ⟨fun h ↦ congrArg (fun a : ULift.{u} (Fin (n + 1)) ↦ a.down.val) (Option.some.inj h),
          fun h ↦ congrArg some (ULift.down_injective (Fin.ext h))⟩
      by_cases h : k.down.val = n
      · simp [h, key.2 h]
      · rw [ite_eq_right h, ite_eq_right (fun w ↦ h (key.1 w))]
        rfl
  have hdrop (n : ℕ) : FinitePointed.IsInert (lmProj.map (drop n)) := by
    intro j
    refine ⟨some ⟨j.down.castSucc⟩, ?_, ?_⟩
    · change (if h : j.down.val < n then some (⟨j.down.val, h⟩ : Fin n) else none).map ULift.up = _
      rw [dite_eq_left (show j.down.val < n from j.down.isLt)]
      rfl
    · intro k hk
      cases k with
      | none => cases hk
      | some k =>
        change (if h : k.down.val < n then some (⟨k.down.val, h⟩ : Fin n) else none).map ULift.up =
          some j at hk
        split_ifs at hk with h
        · exact congrArg some (ULift.down_injective (Fin.ext (congrArg
            (fun a : ULift.{u} (Fin n) ↦ a.down.val) (Option.some.inj hk))))
        · cases hk
  have hdropLeft : FinitePointed.IsInert (lmProj.map dropLeft) := by
    rintro ⟨j⟩
    refine ⟨some ⟨j.succ⟩, ?_, ?_⟩
    · fin_cases j <;> rfl
    · rintro (_ | ⟨k⟩) hk
      · cases hk
      · fin_cases j <;> fin_cases k <;> first | rfl | cases hk
  refine ⟨projA, projM, act, drop, mul, tensor, dropLeft, actRight, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i k
    change (if k.down.val = i.val then some (0 : Fin 1) else none).map ULift.up = _
    split_ifs <;> rfl
  · intro n k
    change (if k.down.val = n then some (0 : Fin 1) else none).map ULift.up = _
    split_ifs <;> rfl
  · exact fun _ ↦ ⟨fun _ ↦ rfl, fun _ _ _ ↦ Iff.rfl⟩
  · intro n k
    change (if h : k.down.val < n then some (⟨k.down.val, h⟩ : Fin n) else none).map ULift.up = _
    split_ifs <;> rfl
  · exact fun _ ↦ ⟨fun _ ↦ rfl, fun _ _ _ ↦ Iff.rfl⟩
  · intro n
    refine ⟨fun k ↦ ?_, fun _ _ _ ↦ Iff.rfl⟩
    change (if k.down.val < n then some (0 : Fin 2) else some 1).map ULift.up = _
    split_ifs <;> rfl
  · intro k
    change (if k.down.val = 0 then none else if k.down.val = 1 then some (0 : Fin 2) else some 1).map ULift.up = _
    split_ifs <;> rfl
  · refine ⟨fun k ↦ ?_, fun _ _ _ ↦ Iff.rfl⟩
    change (if k.down.val = 0 then some (0 : Fin 2) else some 1).map ULift.up = _
    split_ifs <;> rfl
  intro C hC q hOperad hFib CaOp qa Ca Cm cA cM overLM edgeOverLM cocartLM opV mapOverOp
    IsPseudoEnriched HasActionObjects
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 hC
  have hInert : Operad.HasInertLifts (q ≫ lmMap) := hOperad.1
  have hSegal : Operad.HasSegalMappingSpaces (q ≫ lmMap) := hOperad.2.1
  have edgeOverBase {A B : LMObj} {x y : C _⦋0⦌} {e : Edge x y} {f : A ⟶ B}
      (he : edgeOverLM e f) : EdgeOver (q ≫ lmMap) e (lmProj.map f) := by
    change lmMap.app (op ⦋1⦌) (q.app (op ⦋1⦌) e.edge) = _
    rw [show q.app (op ⦋1⦌) e.edge = _ from he]
    exact nerveMap_app_mk₁ lmProj f
  have inertLift {A B : LMObj} {x y : C _⦋0⦌} {e : Edge x y} {f : A ⟶ B}
      (he : edgeOverLM e f) (hc : cocartLM e) (hf : FinitePointed.IsInert (lmProj.map f)) :
      IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge) ∧
        IsCocartesianEdge lmMap (SSet.yonedaEquiv.symm e.edge ≫ q) := by
    have hF : Operad.IsOperadFibration (q ≫ lmMap) lmMap q := hFib
    have h := (hF.isInertEdge_iff _).1 (Operad.isInertEdge_iff.2 ⟨_, _, _, hf, edgeOverBase he, hc⟩)
    exact ⟨h.1, h.2.2⟩
  have projAInert (n : ℕ) (i : Fin n) : FinitePointed.IsInert (lmProj.map (projA n i)) := by
    rw [hprojA]
    exact FinitePointed.isInert_ρ _ _
  have projMInert (n : ℕ) : FinitePointed.IsInert (lmProj.map (projM n)) := by
    rw [hprojM]
    exact FinitePointed.isInert_ρ _ _

  -- Test the two output composites against one lift of the operation.
  have twoProjections {S : LMObj} {f : S ⟶ lmSeq 1} (lift : HABook.liftsOperation q f)
      {X Y A M : C _⦋0⦌} {ψ : Edge X Y} (hψ : edgeOverLM ψ f)
      {eA : Edge Y A} {eM : Edge Y M} {dA : Edge X A} {dM : Edge X M}
      (hA : edgeOverLM eA (projA 1 0)) (hcA : cocartLM eA)
      (hM : edgeOverLM eM (projM 1)) (hcM : cocartLM eM)
      (τA : Edge.CompStruct ψ eA dA) (τM : Edge.CompStruct ψ eM dM)
      (hdA : IsCocartesianEdge q (SSet.yonedaEquiv.symm dA.edge))
      (hdM : IsCocartesianEdge q (SSet.yonedaEquiv.symm dM.edge)) :
      IsCocartesianEdge q (SSet.yonedaEquiv.symm ψ.edge) := by
    let z (i : ULift.{u} (Fin 2)) : C _⦋0⦌ := Fin.cases A (fun _ ↦ M) i.down
    let c (i : ULift.{u} (Fin 2)) : Edge Y (z i) :=
      Fin.cases (motive := fun j ↦ Edge Y (z ⟨j⟩)) eA (fun _ ↦ eM) i.down
    let d (i : ULift.{u} (Fin 2)) : Edge X (z i) :=
      Fin.cases (motive := fun j ↦ Edge X (z ⟨j⟩)) dA (fun _ ↦ dM) i.down
    obtain ⟨_, k, hk⟩ := lift X (EdgeOver.source (show EdgeOver q ψ f from hψ))
    refine HABook.isCocartesianEdge_of_targetProjections hInert hSegal ψ hψ ⟨_, k, hk⟩
      (edgeOverBase hψ).target (z := z) (c := c) (d := d) ?_ ?_ ?_ ?_
    · rintro ⟨i⟩
      fin_cases i
      · exact ⟨hprojA 1 0 ▸ edgeOverBase hA, hcA⟩
      · exact ⟨hprojM 1 ▸ edgeOverBase hM, hcM⟩
    · rintro ⟨i⟩
      fin_cases i
      · exact (inertLift hA hcA (projAInert 1 0)).2
      · exact (inertLift hM hcM (projMInert 1)).2
    · rintro ⟨i⟩
      exact Fin.cases (motive := fun j ↦ Edge.CompStruct ψ (c ⟨j⟩) (d ⟨j⟩)) τA (fun _ ↦ τM) i
    · rintro ⟨i⟩
      fin_cases i
      · exact hdA
      · exact hdM
  constructor

  -- Forward implication. Lift the unary action and test its right-hand extension.
  · intro hq
    have lifts {S T : LMObj} (f : S ⟶ T) : HABook.liftsOperation q f := by
      intro x hx
      obtain ⟨_, k, hk⟩ := HABook.exists_actionLift hq f hx
      exact ⟨_, k, hk⟩
    constructor
    · refine ⟨HigherToposTheory.isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq, ?_⟩
      intro n X Xa X' Cprod M N eDrop αa eA' eM eM' ψ _ _ _ _ hDrop hcDrop _ hLift
        hA' hcA' hM hcM hM' hcM' hψ hAcomp hMcomp
      obtain ⟨ea, hea, hca⟩ := hLift
      have hα : IsCocartesianEdge q (SSet.yonedaEquiv.symm αa.edge) := by
        rw [← hea]
        exact (HigherToposTheory.CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hq
          (IsPullback.of_hasPullback _ _) ea).1 hca
      obtain ⟨δ, ⟨τDrop⟩, ⟨τA⟩⟩ := hAcomp
      have hδ := (isCocartesianEdge_iff_of_compStruct τDrop (inertLift hDrop hcDrop (hdrop n)).1).1 hα
      have hψc := twoProjections (lifts _) hψ hA' hcA' hM' hcM' τA hMcomp.some hδ
        (inertLift hM hcM (projMInert n)).1
      have hN := nerveFiber_over (p := q) (M := objM) N
      rw [← hTensorComp n]
      exact HABook.exists_modulePrecomposition_of_cocartesian q (act 1) hN hψ hψc
    · intro M c X₁ eA eM hX₁ _ _ _ _
      obtain ⟨M', φ, hφ, hcφ⟩ := HABook.exists_actionLift hq (act 1) hX₁
      refine ⟨M', φ, hφ, ?_⟩
      intro c' N Y₂ Y₁ e₂c' e₂Drop e₁c' e₁M' ψ _ _ h₂A hc₂A h₂Drop hc₂Drop
        h₁A hc₁A h₁M hc₁M hψ hAcomp hMcomp
      obtain ⟨δ, ⟨τDrop⟩, ⟨τM⟩⟩ := hMcomp
      have hδ := (isCocartesianEdge_iff_of_compStruct τDrop (inertLift h₂Drop hc₂Drop hdropLeft).1).1 hcφ
      have hψc := twoProjections (lifts _) hψ h₁A hc₁A h₁M hc₁M hAcomp.some τM
        (inertLift h₂A hc₂A (projAInert 2 0)).1 hδ
      have hN := nerveFiber_over (p := q) (M := objM) N
      exact HABook.arityTwoComparison q (act 1) (act 2) actRight hcomp ψ hN hψ hψc

  -- Converse. Start with the base operad and the inert operations.
  · rintro ⟨hPseudo, hAction⟩
    have hLM : Operad.IsInfinityOperad lmMap := HABook.leftModuleOperad.{u}.2.2.1
    have hF : Operad.IsOperadFibration (q ≫ lmMap) lmMap q := hFib
    have uniqueImage {S T : LMObj} (f : S ⟶ T) (hf : inert (lmProj.map f))
        {U : LMObj} (g : S ⟶ U) (hg : ComposableArrows.mk₁ (lmProj.map g) =
          ComposableArrows.mk₁ (lmProj.map f)) : ComposableArrows.mk₁ g = ComposableArrows.mk₁ f := by
      rcases T with ⟨⟨n⟩, t⟩
      rcases U with ⟨⟨k⟩, v⟩
      obtain rfl : k = n := congrArg (fun a : ComposableArrows FinitePointed.{u} 1 ↦
        (a.obj 1).arity) hg
      have hfg : g.1.1 = f.1.1 := mk₁_injective hg
      have hvt : v = t := by
        funext j
        apply Bool.eq_iff_iff.mpr
        constructor
        · intro hj
          obtain ⟨a, ha, -⟩ := g.2.2 j hj
          exact f.2.1 a.1 ha j (by rw [← hfg]; exact a.2)
        · intro hj
          obtain ⟨a, ha, -⟩ := f.2.2 j hj
          exact g.2.1 a.1 ha j (by rw [hfg]; exact a.2)
      subst v
      have std {V : LMObj} (a : S ⟶ V) (ha : FinitePointed.IsInert (lmProj.map a)) :
          isStdOrd a := by
        intro j b c
        obtain rfl : b = c := Subtype.ext (Option.some.inj ((ha j).unique b.2 c.2))
        exact iff_of_true ((a.1.2 j).2.1 b) le_rfl
      have hi : FinitePointed.IsInert (lmProj.map g) := by
        rw [show lmProj.map g = lmProj.map f from hfg]
        exact hf
      exact congrArg _ (ordered_ext g f (std g hi) (std f hf) hfg)
    have liftSpecified {S T : LMObj} (f : S ⟶ T) (hf : inert (lmProj.map f))
        {x : C _⦋0⦌} (hx : overLM x S) :
        ∃ (y : C _⦋0⦌) (e : Edge x y), edgeOverLM e f ∧ cocartLM e := by
      exact HABook.exists_inertLift_of_uniqueImage (q := q) lmProj hInert f hf hx (uniqueImage f hf)
    have reverseUnary {x : C _⦋0⦌} (hx : overLM x (lmSeq 1)) :
        ∃ (c : Ca _⦋0⦌) (m : Cm _⦋0⦌) (a : Edge x (cA c)) (b : Edge x (cM m)),
          edgeOverLM a (projA 1 0) ∧ cocartLM a ∧ edgeOverLM b (projM 1) ∧ cocartLM b := by
      obtain ⟨y, a, ha, hca⟩ := liftSpecified (projA 1 0) (projAInert 1 0) hx
      obtain ⟨z, b, hb, hcb⟩ := liftSpecified (projM 1) (projMInert 1) hx
      obtain ⟨c, hc⟩ := exists_nerveFiber_vertex (EdgeOver.target (p := q) (e := a) (f := projA 1 0) ha)
      obtain ⟨m, hm⟩ := exists_nerveFiber_vertex (EdgeOver.target (p := q) (e := b) (f := projM 1) hb)
      exact ⟨c, m, Edge.mk a.edge a.src_eq (a.tgt_eq.trans hc.symm),
        Edge.mk b.edge b.src_eq (b.tgt_eq.trans hm.symm), ha, hca, hb, hcb⟩

    -- All operations with algebra target admit lifts, even with unused module inputs.
    have algebraTotal (ea : (Δ[1] : SSet.{u}) ⟶ CaOp) (hc : IsCocartesianEdge qa ea) :
        IsCocartesianEdge q (ea ≫ pullback.fst q assocInc) := by
      refine HABook.algebraLift_total assocToLM lmToAssoc rfl ?_ (fun _ _ _ ↦ HEq.rfl)
        (IsPullback.of_hasPullback q assocInc) ea hc
      rintro X ⟨Y, t⟩ g
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext i
      change false = t i
      cases hi : t i with
      | false => rfl
      | true =>
        obtain ⟨_, h, _⟩ := g.2.2 i hi
        exact False.elim (Bool.false_ne_true h)
    have algebraStage {S T : AssocObj} (f : S ⟶ T) :
        HABook.liftsOperation q (assocToLM.map f) := by
      intro x hx
      obtain ⟨y, e, he, ea, heq, hc⟩ := HABook.exists_algebraLift (q := q) assocToLM hPseudo.1 f hx
      exact ⟨y, e, he, heq ▸ algebraTotal ea hc⟩
    let color (T : LMObj) (i : ULift.{u} (Fin T.1.down)) : LMObj := ⟨⟨1⟩, fun _ ↦ T.2 i⟩
    have assemble (T : LMObj) (z : ULift.{u} (Fin T.1.down) → C _⦋0⦌)
        (hz : ∀ i, overLM (z i) (color T i)) :
        ∃ (y : C _⦋0⦌) (c : ∀ i, Edge y (z i)), overLM y T ∧
          ∀ i, IsCocartesianLift (q ≫ lmMap) (c i) (FinitePointed.ρ (lmProj.obj T) i) := by
      refine HABook.exists_object_over_of_projections (q := q) lmProj hOperad.2.2 T
        (color T) (fun _ ↦ rfl) z hz ?_
      rcases T with ⟨⟨n⟩, t⟩
      rintro ⟨⟨k⟩, v⟩ hs H
      obtain rfl : k = n := congrArg FinitePointed.arity hs
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext i
      obtain ⟨g, hg⟩ := H i
      have h : g.1.1 = FinitePointed.ρ (FinitePointed.obj k) i := mk₁_injective hg
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hi
        exact g.2.1 i hi ⟨0⟩ (by rw [h]; simp [FinitePointed.ρ])
      · intro hi
        obtain ⟨a, ha, -⟩ := g.2.2 ⟨0⟩ hi
        have heq : a.1 = i := by
          have hh := (congrArg (fun r ↦ r.toFun (some a.1)) h.symm).trans a.2
          exact Option.some.inj ((FinitePointed.isInert_ρ (FinitePointed.obj k) i ⟨0⟩).unique
            hh (by simp [FinitePointed.ρ]))
        exact heq ▸ ha
    let out (T : LMObj) (i : ULift.{u} (Fin T.1.down)) : T ⟶ color T i :=
      ⟨ordered (FinitePointed.ρ (lmProj.obj T) i), by
        have hi (j : ULift.{u} (Fin 1)) :
            (FinitePointed.ρ (lmProj.obj T) i).toFun (some i) = some j := by
          obtain rfl : j = ⟨0⟩ := Subsingleton.elim _ _
          simp [FinitePointed.ρ]
        have heq (j : ULift.{u} (Fin 1)) (b : fiber (FinitePointed.ρ (lmProj.obj T) i) j) :
            b.1 = i := Option.some.inj ((FinitePointed.isInert_ρ _ i j).unique b.2 (hi j))
        refine ⟨fun a ha j hj ↦ ?_, fun j hj ↦ ?_⟩
        · exact (heq j ⟨a, hj⟩ : a = i) ▸ ha
        · refine ⟨⟨i, hi j⟩, hj, fun b hne ↦ False.elim (hne (Subtype.ext (heq j b))), ?_⟩
          intro b
          change b.1.down ≤ i.down
          rw [heq j b]⟩
    have assembleOperation {S T : LMObj} (f : S ⟶ T) {x : C _⦋0⦌} (hx : overLM x S)
        {z : ULift.{u} (Fin T.1.down) → C _⦋0⦌} (d : ∀ i, Edge x (z i))
        (hd : ∀ i, edgeOverLM (d i) (f ≫ out T i)) :
        ∃ (y : C _⦋0⦌) (e : Edge x y) (c : ∀ i, Edge y (z i)), edgeOverLM e f ∧
          ∀ i, edgeOverLM (c i) (out T i) ∧ cocartLM (c i) ∧
            Nonempty (Edge.CompStruct e (c i) (d i)) := by
      obtain ⟨y, e, c, he, hc⟩ := HABook.exists_operation_of_components lmProj hSegal hLM.2.1
        hF.1 f hx (U := color T) (out T) (fun _ ↦ rfl)
        (fun i ↦ uniqueImage (out T i) (FinitePointed.isInert_ρ _ i)) d hd
        (assemble T z fun i ↦ EdgeOver.target (hd i))
      exact ⟨y, e, c, he, fun i ↦ ⟨(hc i).1, (hc i).2.1.2, (hc i).2.2⟩⟩
    have allProjections {S T : LMObj} (f : S ⟶ T) {x : C _⦋0⦌} (hx : overLM x S)
        {z : ULift.{u} (Fin T.1.down) → C _⦋0⦌} (d : ∀ i, Edge x (z i))
        (hd : ∀ i, edgeOverLM (d i) (f ≫ out T i)) :
        ∃ (y : C _⦋0⦌) (e : Edge x y) (c : ∀ i, Edge y (z i)), edgeOverLM e f ∧
          (∀ i, edgeOverLM (c i) (out T i) ∧ cocartLM (c i) ∧
            Nonempty (Edge.CompStruct e (c i) (d i))) ∧
          ∀ i, IsCocartesianEdge q (SSet.yonedaEquiv.symm (d i).edge) →
            ∀ {w : C _⦋0⦌} (r : Edge y w) (l : Edge x w),
              IsCocartesianLift (q ≫ lmMap) r (FinitePointed.ρ (lmProj.obj T) i) →
              Edge.CompStruct e r l → IsCocartesianEdge q (SSet.yonedaEquiv.symm l.edge) := by
      obtain ⟨y, e, c, he, hc⟩ := assembleOperation f hx d hd
      refine ⟨y, e, c, he, hc, ?_⟩
      intro i hi w r l hr τ
      exact HABook.replace_projection ⟨edgeOverBase (hc i).1, (hc i).2.1⟩ hr
        (hc i).2.2.some τ hi
    have assemblePair {a m : C _⦋0⦌} (ha : overLM a objA) (hm : overLM m objM) :
        ∃ (y : C _⦋0⦌) (ca : Edge y a) (cm : Edge y m), overLM y (lmSeq 1) ∧
          edgeOverLM ca (projA 1 0) ∧ cocartLM ca ∧ edgeOverLM cm (projM 1) ∧ cocartLM cm := by
      let z (i : ULift.{u} (Fin 2)) : C _⦋0⦌ := Fin.cases a (fun _ ↦ m) i.down
      obtain ⟨y, c, hy, hc⟩ := assemble (lmSeq 1) z (by
        rintro ⟨i⟩
        fin_cases i
        · exact ha
        · exact hm)
      refine ⟨y, c ⟨0⟩, c ⟨1⟩, hy, ?_, (hc ⟨0⟩).2, ?_, (hc ⟨1⟩).2⟩
      · exact HABook.edgeOver_of_uniqueImage (q := q) (e := c ⟨0⟩) lmProj (projA 1 0) hy
          (by rw [hprojA]; exact (hc ⟨0⟩).1) (uniqueImage _ (projAInert 1 0))
      · exact HABook.edgeOver_of_uniqueImage (q := q) (e := c ⟨1⟩) lmProj (projM 1) hy
          (by rw [hprojM]; exact (hc ⟨1⟩).1) (uniqueImage _ (projMInert 1))
    have pairEdge {S : LMObj} (f : S ⟶ lmSeq 1) {x y a m : C _⦋0⦌}
        (hx : overLM x S) (hy : overLM y (lmSeq 1))
        {ca : Edge y a} {cm : Edge y m} (ha : edgeOverLM ca (projA 1 0)) (hca : cocartLM ca)
        (hm : edgeOverLM cm (projM 1)) (hcm : cocartLM cm)
        {da : Edge x a} {dm : Edge x m} (hda : edgeOverLM da (f ≫ projA 1 0))
        (hdm : edgeOverLM dm (f ≫ projM 1)) :
        ∃ ψ : Edge x y, edgeOverLM ψ f ∧ Nonempty (Edge.CompStruct ψ ca da) ∧
          Nonempty (Edge.CompStruct ψ cm dm) := by
      let U (i : ULift.{u} (Fin 2)) : LMObj := Fin.cases objA (fun _ ↦ objM) i.down
      let r (i : ULift.{u} (Fin 2)) : lmSeq 1 ⟶ U i :=
        Fin.cases (motive := fun j ↦ lmSeq 1 ⟶ U ⟨j⟩) (projA 1 0) (fun _ ↦ projM 1) i.down
      let z (i : ULift.{u} (Fin 2)) : C _⦋0⦌ := Fin.cases a (fun _ ↦ m) i.down
      let c (i : ULift.{u} (Fin 2)) : Edge y (z i) :=
        Fin.cases (motive := fun j ↦ Edge y (z ⟨j⟩)) ca (fun _ ↦ cm) i.down
      let d (i : ULift.{u} (Fin 2)) : Edge x (z i) :=
        Fin.cases (motive := fun j ↦ Edge x (z ⟨j⟩)) da (fun _ ↦ dm) i.down
      obtain ⟨ψ, hψ, τ⟩ := (HABook.mappingSpaceProduct_over_operation (q := q) lmProj hSegal
        hLM.2.1 f hx hy (U := U) (r := r) (z := z) (c := c)
        (by rintro ⟨i⟩; fin_cases i; exact ha; exact hm)
        (by
          rintro ⟨i⟩
          fin_cases i
          · exact ⟨hprojA 1 0 ▸ edgeOverBase ha, hca⟩
          · exact ⟨hprojM 1 ▸ edgeOverBase hm, hcm⟩)
        hF.1).exists_edge d (by rintro ⟨i⟩; fin_cases i; exact hda; exact hdm)
      exact ⟨ψ, hψ, τ ⟨(0 : Fin 2)⟩, τ ⟨(1 : Fin 2)⟩⟩
    have tensorA (n : ℕ) : tensor n ≫ projA 1 0 = drop n ≫ mul n := by
      refine ordered_ext _ _ (ordered_comp _ _ (fun _ _ _ ↦ Iff.rfl) (fun _ _ _ ↦ Iff.rfl) ?_)
        (ordered_comp _ _ (fun _ _ _ ↦ Iff.rfl) (fun _ _ _ ↦ Iff.rfl) ?_) ?_
      · intro a b ja jb ha hb hab
        have value (i : ULift.{u} (Fin (n + 1))) (j : ULift.{u} (Fin 2))
            (h : (tensor n).1.1.toFun (some i) = some j) : j.down.val = if i.down.val < n then 0 else 1 := by
          change (if i.down.val < n then some (0 : Fin 2) else some 1).map ULift.up = some j at h
          split_ifs at h ⊢ <;> cases h <;> rfl
        change ja.down.val ≤ jb.down.val
        rw [value a ja ha, value b jb hb]
        change a.down.val ≤ b.down.val at hab
        split_ifs <;> omega
      · intro a b ja jb ha hb hab
        have value (i : ULift.{u} (Fin (n + 1))) (j : ULift.{u} (Fin n))
            (h : (drop n).1.1.toFun (some i) = some j) : j.down.val = i.down.val := by
          change (if h : i.down.val < n then some (⟨i.down.val, h⟩ : Fin n) else none).map ULift.up = some j at h
          split_ifs at h <;> cases h; rfl
        change ja.down.val ≤ jb.down.val
        rw [value a ja ha, value b jb hb]
        exact hab
      · apply Pointed.Hom.ext
        funext k
        rcases k with (_ | ⟨i⟩)
        · rfl
        · change ((if i.down.val < n then some (0 : Fin 2) else some 1).map ULift.up).bind
              (fun j ↦ (if j.down.val = 0 then some (0 : Fin 1) else none).map ULift.up) =
            ((if h : i.down.val < n then some (⟨i.down.val,h⟩ : Fin n) else none).map ULift.up).bind
              (fun _ ↦ some (ULift.up.{u} (0 : Fin 1)))
          split_ifs <;> rfl
    have tensorM (n : ℕ) : tensor n ≫ projM 1 = projM n := by
      apply mk₁_injective
      apply uniqueImage _ (projMInert n)
      apply congrArg ComposableArrows.mk₁
      apply Pointed.Hom.ext
      funext k
      rcases k with (_ | ⟨i⟩)
      · rfl
      · change ((if i.down.val < n then some (0 : Fin 2) else some 1).map ULift.up).bind
            (fun j ↦ (if j.down.val = 1 then some (0 : Fin 1) else none).map ULift.up) =
          (if i.down.val = n then some (0 : Fin 1) else none).map ULift.up
        have hi : i.down.val < n + 1 := i.down.isLt
        split_ifs <;> first | rfl | omega
    have totalInert {S T : LMObj} {f : S ⟶ T} {x y : C _⦋0⦌} {e : Edge x y}
        (he : EdgeOver q e f) (hi : inert (lmProj.map f))
        (hc : IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge)) : cocartLM e := by
      obtain ⟨v, d, hd, hdc⟩ := liftSpecified f hi he.source
      refine HigherAlgebra.Operads.isCocartesianEdge_comp q lmMap _ hc ?_
      have hh := (inertLift hd hdc hi).2
      rw [SSet.yonedaEquiv_symm_comp, show q.app _ e.edge = _ from he.trans (Eq.symm hd),
        ← SSet.yonedaEquiv_symm_comp]
      exact hh
    have pseudoStandard {n : ℕ} {x y z : C _⦋0⦌} {M : Cm _⦋0⦌} {ψ : Edge x y}
        {ca : Edge y z} {cm : Edge y (cM M)} {a : Edge x z} {m : Edge x (cM M)}
        (hψ : EdgeOver q ψ (tensor n))
        (ha : EdgeOver q ca (projA 1 0)) (hca : cocartLM ca)
        (hm : EdgeOver q cm (projM 1)) (hcm : cocartLM cm)
        (τa : Edge.CompStruct ψ ca a) (τm : Edge.CompStruct ψ cm m)
        (hA : IsCocartesianEdge q (SSet.yonedaEquiv.symm a.edge))
        (hM : IsCocartesianEdge q (SSet.yonedaEquiv.symm m.edge)) (N : Cm _⦋0⦌) :
        HABook.compares q (cM N) ψ (act 1) (act n) := by
      obtain ⟨xa, d, hd, hcd⟩ := liftSpecified (drop n) (hdrop n) hψ.source
      have hd' : EdgeOver q d (drop n) := hd
      have hdc := (inertLift hd hcd (hdrop n)).1
      have ha' := hψ.comp τa ha
      have hm' := hψ.comp τm hm
      rw [tensorA] at ha'
      rw [tensorM] at hm'
      obtain ⟨α, hα, ⟨σ⟩⟩ := HABook.factor_after_selection (mul n) ⟨hd', hdc⟩ ha'
      have hαc := (isCocartesianEdge_iff_of_compStruct σ hdc).2 hA
      have ht := HABook.restricted_tensor assocToLM (S := ⟨n⟩) (T := ⟨1⟩)
        (ordered (pointMap fun _ ↦ some 0)) hα hαc
      exact hPseudo.2 n x xa y z M N d α ca m cm ψ hψ.source hd'.target hψ.target ha.target
        hd hcd hα ht ha hca hm' (totalInert hm' (projMInert n) hM) hm hcm hψ
        ⟨a, ⟨σ⟩, ⟨τa⟩⟩ ⟨τm⟩
    have recognize {L M : LMObj} {a : L ⟶ M} {x y : C _⦋0⦌} {e : Edge x y}
        (he : edgeOverLM e a)
        (ha : ∀ (c : Ca _⦋0⦌) (g : M ⟶ objA), HABook.compares q (cA c) e g (a ≫ g))
        (hm : ∀ (m : Cm _⦋0⦌) (g : M ⟶ objM), HABook.compares q (cM m) e g (a ≫ g)) :
        IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge) := by
      refine HABook.isCocartesianEdge_of_unary_comparisons lmProj hInert hSegal hLM.2.1 hF.1
        (e := e) (a := a) he ?_
      rintro ⟨⟨k⟩, t⟩ z g ht hz
      obtain rfl : k = 1 := congrArg FinitePointed.arity ht
      have colorEq : t = fun _ ↦ t ⟨0⟩ := by
        funext i
        exact congrArg t (ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _))
      have aux (T : LMObj) (H : ∀ (m : (nerveFiber q T) _⦋0⦌) (g : M ⟶ T),
          HABook.compares q ((nerveFiberι q T).app (op ⦋0⦌) m) e g (a ≫ g))
          (w : (⟨⟨1⟩, t⟩ : LMObj) = T) : HABook.compares q z e g (a ≫ g) := by
        subst T
        obtain ⟨m, rfl⟩ := exists_nerveFiber_vertex hz
        exact H m g
      cases ht₀ : t ⟨0⟩ with
      | false => exact aux objA ha (Sigma.ext rfl (heq_of_eq (colorEq.trans (by rw [ht₀]))))
      | true => exact aux objM hm (Sigma.ext rfl (heq_of_eq (colorEq.trans (by rw [ht₀]))))
    have inertStage {S T : LMObj} (f : S ⟶ T) (hf : inert (lmProj.map f)) :
        HABook.liftsOperation q f := by
      intro x hx
      obtain ⟨y, e, he, hc⟩ := liftSpecified f hf hx
      exact ⟨y, e, he, (inertLift he hc hf).1⟩
    have factorPure {S : LMObj} {T : AssocObj} (f : S ⟶ assocToLM.obj T) :
        ∃ (R : AssocObj) (i : S ⟶ assocToLM.obj R) (a : R ⟶ T),
          inert (lmProj.map i) ∧ i ≫ assocToLM.map a = f := by
      obtain ⟨R, i, a, hi, ha, rfl⟩ := HABook.factor_algebra_inputs lmProj hLM.1 f
      have hr : R = assocToLM.obj R.1 := by
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext k
        change R.2 k = false
        cases hk : R.2 k with
        | false => rfl
        | true =>
          cases h : (lmProj.map a).toFun (some k) with
          | none => exact False.elim (ha k h)
          | some j => exact False.elim (Bool.false_ne_true (a.2.1 k hk j h))
      generalize h : R.1 = U at hr
      subst R
      exact ⟨U, i, a.1, hi, rfl⟩
    have pureStage {S : LMObj} {T : AssocObj} (f : S ⟶ assocToLM.obj T) :
        HABook.liftsOperation q f := by
      obtain ⟨R, i, a, hi, rfl⟩ := factorPure f
      exact HABook.liftsOperation.comp q (inertStage i hi) (algebraStage a)
    let goodAlgebras {T : LMObj} {x y : C _⦋0⦌} (e : Edge x y) (_ : overLM y T) :=
      ∀ i, T.2 i = false → ∀ {w : C _⦋0⦌} (r : Edge y w) (d : Edge x w),
        IsCocartesianLift (q ≫ lmMap) r (FinitePointed.ρ (lmProj.obj T) i) →
        Edge.CompStruct e r d → IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge)
    have selectPure {S T : LMObj} {U : AssocObj} {f : S ⟶ T} {s : T ⟶ assocToLM.obj U}
        {x y v : C _⦋0⦌} {e : Edge x y} {u : Edge y v} {l : Edge x v}
        (τ : Edge.CompStruct e u l) (he : EdgeOver q e f) (hu : EdgeOver q u s)
        (hs : inert (lmProj.map s)) (hc : cocartLM u) (H : goodAlgebras e he.target) :
        IsCocartesianEdge q (SSet.yonedaEquiv.symm l.edge) := by
      refine HABook.selected_outputs lmProj hInert hSegal hF.1 τ he hu hs hc (pureStage _) ?_
      intro i j hij
      apply H i
      cases ht : T.2 i with
      | false => rfl
      | true => exact False.elim (Bool.false_ne_true (s.2.1 i ht j hij))
    have algebraTest {S T : LMObj} {f : S ⟶ T} {x y : C _⦋0⦌} {e : Edge x y}
        (he : EdgeOver q e f) (H : goodAlgebras e he.target)
        (c : Ca _⦋0⦌) (g : T ⟶ objA) : HABook.compares q (cA c) e g (f ≫ g) := by
      obtain ⟨R, s, a, hs, rfl⟩ := factorPure (T := ⟨1⟩) g
      obtain ⟨v, u, hu, hc⟩ := liftSpecified s hs he.target
      obtain ⟨l, ⟨τ⟩⟩ := exists_compStruct e u
      have hu' : EdgeOver q u s := hu
      have hz := nerveFiber_over (p := q) (M := objA) c
      have Hs := HABook.exists_modulePrecomposition_of_cocartesian q (assocToLM.map a) hz
        hu' (inertLift hu hc hs).1
      apply (HABook.compares_triangle_iff τ he hu' rfl rfl Hs).1
      rw [← Category.assoc]
      exact HABook.exists_modulePrecomposition_of_cocartesian q (assocToLM.map a) hz
        (he.comp τ hu') (selectPure τ he hu' hs hc H)

    -- Normalize a contraction into the action pair before applying pseudo-enrichment.
    have pseudoPair {S : LMObj} {b : S ⟶ lmSeq 1} {x y z : C _⦋0⦌} {M : Cm _⦋0⦌}
        {ψ : Edge x y} {ca : Edge y z} {cm : Edge y (cM M)} {a : Edge x z} {m : Edge x (cM M)}
        (hb : sameColor b) (hψ : EdgeOver q ψ b)
        (ha : EdgeOver q ca (projA 1 0)) (hca : cocartLM ca)
        (hm : EdgeOver q cm (projM 1)) (hcm : cocartLM cm)
        (τa : Edge.CompStruct ψ ca a) (τm : Edge.CompStruct ψ cm m)
        (hA : IsCocartesianEdge q (SSet.yonedaEquiv.symm a.edge))
        (hM : IsCocartesianEdge q (SSet.yonedaEquiv.symm m.edge)) (N : Cm _⦋0⦌) :
        HABook.compares q (cM N) ψ (act 1) (b ≫ act 1) := by
      obtain ⟨n, s, hs, rfl⟩ := normalizePair b hb
      obtain ⟨v, r, hr, hcr⟩ := liftSpecified s hs hψ.source
      have hrc := (inertLift hr hcr hs).1
      have hr' : EdgeOver q r s := hr
      obtain ⟨k, hk, ⟨σ⟩⟩ := HABook.factor_after_selection (tensor n) ⟨hr', hrc⟩ hψ
      obtain ⟨a', ⟨υa⟩⟩ := exists_compStruct k ca
      obtain ⟨m', ⟨υm⟩⟩ := exists_compStruct k cm
      have htest := pseudoStandard hk ha hca hm hcm υa υm
        (HABook.cancel_selection σ τa υa hrc hA) (HABook.cancel_selection σ τm υm hrc hM) N
      rw [Category.assoc, hTensorComp]
      apply (HABook.compares_triangle_iff σ hr' hk (hTensorComp n) rfl htest).2
      exact HABook.exists_modulePrecomposition_of_cocartesian q (act n)
        (nerveFiber_over (p := q) (M := objM) N) hr' hrc
    have contractPure {S T : LMObj} {U : AssocObj} {f : S ⟶ T} {g : T ⟶ assocToLM.obj U}
        {x y z : C _⦋0⦌} {e : Edge x y} {d : Edge y z} {l : Edge x z}
        (he : EdgeOver q e f) (H : goodAlgebras e he.target)
        (hd : IsCocartesianLift q d g) (τ : Edge.CompStruct e d l) :
        IsCocartesianEdge q (SSet.yonedaEquiv.symm l.edge) := by
      obtain ⟨R, s, a, hs, rfl⟩ := factorPure g
      obtain ⟨v, r, hr, hc⟩ := liftSpecified s hs he.target
      exact HABook.contract_selection (assocToLM.map a) ⟨hr, (inertLift hr hc hs).1⟩ hd τ
        fun _ σ ↦ selectPure σ he hr hs hc H
    have blockComponent {S T : LMObj} (a : S ⟶ T)
        (ha : ∀ i k, a.1.1.toFun (some i) = some k → S.2 i = T.2 k)
        (i : ULift.{u} (Fin T.1.down)) : HABook.liftsOperation q (a ≫ out T i) := by
      cases hi : T.2 i with
      | false =>
        have eq : color T i = assocToLM.obj ⟨1⟩ := Sigma.ext rfl
          (heq_of_eq (funext fun _ ↦ hi))
        have aux (U : LMObj) (g : S ⟶ U) (h : U = assocToLM.obj ⟨1⟩) : HABook.liftsOperation q g := by
          subst U
          exact pureStage g
        exact aux _ _ eq
      | true =>
        apply inertStage
        obtain ⟨k, hk, ho, _⟩ := a.2.2 i hi
        intro j
        refine ⟨some k.1, (FinitePointed.comp_ρ_toFun_eq_some_iff (lmProj.map a) i j _).2 k.2, ?_⟩
        intro l hl
        have hl' := (FinitePointed.comp_ρ_toFun_eq_some_iff (lmProj.map a) i j l).1 hl
        cases l with
        | none => exact False.elim (Option.some_ne_none i (hl'.symm.trans (lmProj.map a).map_point))
        | some l =>
          have eq : (⟨l, hl'⟩ : fiber a.1.1 i) = k := by
            by_contra hne
            exact Bool.false_ne_true ((ho ⟨l, hl'⟩ hne).symm.trans ((ha l i hl').trans hi))
          exact congrArg some (congrArg (fun b : fiber a.1.1 i ↦ b.1) eq)

    -- The first stage contracts algebra blocks and preserves the module inputs.
    have blockStage {S T : LMObj} (a : S ⟶ T)
        (ha : ∀ i k, a.1.1.toFun (some i) = some k → S.2 i = T.2 k) :
        HABook.liftsOperation q a := by
      intro x hx
      obtain ⟨y, e, he, H⟩ := HABook.block_candidate (q := q) lmProj a hx (U := color T)
        (out T) (fun _ ↦ rfl) (blockComponent a ha) (fun d hd ↦ assembleOperation a hx d hd)
      refine ⟨y, e, he, recognize he (algebraTest he (fun i _ ↦ H i)) ?_⟩
      intro m g
      obtain ⟨n, s, hs, rfl⟩ := normalize g
      let b := s ≫ tensor n
      have hb : sameColor b := colorComp (inertColor hs) (tensorColor n)
      obtain ⟨t, k, hk, K⟩ := HABook.block_candidate (q := q) lmProj b he.target
        (U := color (lmSeq 1)) (out (lmSeq 1)) (fun _ ↦ rfl) (blockComponent b hb)
        (fun d hd ↦ assembleOperation b he.target d hd)
      obtain ⟨c, M, ca, cm, hca, hca', hcm, hcm'⟩ := reverseUnary hk.target
      have hca₀ : EdgeOver q ca (projA 1 0) := hca
      have hcm₀ : EdgeOver q cm (projM 1) := hcm
      obtain ⟨da, ⟨τa⟩⟩ := exists_compStruct k ca
      obtain ⟨dm, ⟨τm⟩⟩ := exists_compStruct k cm
      have hda := K ⟨(0 : Fin 2)⟩ ca da ⟨hprojA 1 0 ▸ edgeOverBase hca, hca'⟩ τa
      have hdm := K ⟨(1 : Fin 2)⟩ cm dm ⟨hprojM 1 ▸ edgeOverBase hcm, hcm'⟩ τm
      have Hk := pseudoPair hb hk hca₀ hca' hcm₀ hcm' τa τm hda hdm m
      obtain ⟨l, ⟨σ⟩⟩ := exists_compStruct e k
      obtain ⟨wa, ⟨υa⟩, ⟨ta⟩⟩ := HABook.paste_projection σ τa
      obtain ⟨wm, ⟨υm⟩, ⟨tm⟩⟩ := HABook.paste_projection σ τm
      have hwa := contractPure (U := ⟨1⟩) he (fun i _ ↦ H i) ⟨hk.comp τa hca₀, hda⟩ υa
      have hi : inert (lmProj.map (b ≫ projM 1)) := by
        have hcol := colorComp hb (inertColor (a := projM 1) (projMInert 1))
        intro j
        obtain ⟨v, _, hv, _⟩ := (b ≫ projM 1).2.2 j rfl
        refine ⟨some v.1, v.2, ?_⟩
        rintro (_ | i) hi
        · exact False.elim (Option.some_ne_none j (hi.symm.trans (lmProj.map (b ≫ projM 1)).map_point))
        · have heq : (⟨i, hi⟩ : fiber (b ≫ projM 1).1.1 j) = v := by
            by_contra hne
            exact Bool.false_ne_true ((hv _ hne).symm.trans (hcol i j hi))
          exact congrArg some (congrArg (fun v : fiber (b ≫ projM 1).1.1 j ↦ v.1) heq)
      obtain ⟨i, hi'⟩ := HABook.unary_projection (lmProj.map (b ≫ projM 1)) hi
      have hdm' := hk.comp τm hcm₀
      have hwm := H i dm wm ⟨hi' ▸ edgeOverBase hdm', totalInert hdm' hi hdm⟩ υm
      have Hl := pseudoPair (colorComp (a := a) ha hb) (he.comp σ hk)
        hca₀ hca' hcm₀ hcm' ta tm hwa hwm m
      have w : b ≫ act 1 = s ≫ act n := by unfold b; rw [Category.assoc, hTensorComp]
      rw [w] at Hk
      rw [Category.assoc a b, w] at Hl
      exact (HABook.compares_triangle_iff σ he hk w rfl Hk).1 Hl
    have rightA : actRight ≫ projA 1 0 = projA 2 0 := by
      apply mk₁_injective
      apply uniqueImage _ (projAInert 2 0)
      apply congrArg ComposableArrows.mk₁
      apply Pointed.Hom.ext
      funext k
      rcases k with _ | ⟨⟨i⟩⟩
      · rfl
      · change Fin 3 at i
        fin_cases i <;> rfl
    have rightM : actRight ≫ projM 1 = dropLeft ≫ act 1 := by
      refine ordered_ext _ _ (ordered_comp _ _ (fun _ _ _ ↦ Iff.rfl) (fun _ _ _ ↦ Iff.rfl) ?_)
        (ordered_comp _ _ (fun _ _ _ ↦ Iff.rfl) (fun _ _ _ ↦ Iff.rfl) ?_) ?_
      · intro a b ja jb ha hb hab
        have value (i : ULift.{u} (Fin 3)) (j : ULift.{u} (Fin 2))
            (h : actRight.1.1.toFun (some i) = some j) : j.down.val = if i.down.val = 0 then 0 else 1 := by
          change (if i.down.val = 0 then some (0 : Fin 2) else some 1).map ULift.up = some j at h
          split_ifs at h ⊢ <;> cases h <;> rfl
        change ja.down.val ≤ jb.down.val
        rw [value a ja ha, value b jb hb]
        change a.down.val ≤ b.down.val at hab
        split_ifs <;> omega
      · intro a b ja jb ha hb hab
        have value (i : ULift.{u} (Fin 3)) (j : ULift.{u} (Fin 2))
            (h : dropLeft.1.1.toFun (some i) = some j) : j.down.val + 1 = i.down.val := by
          rcases i with ⟨i⟩
          fin_cases i <;> cases h <;> rfl
        have h₁ := value a ja ha
        have h₂ := value b jb hb
        change ja.down.val ≤ jb.down.val
        change a.down.val ≤ b.down.val at hab
        omega
      · apply Pointed.Hom.ext
        funext k
        rcases k with _ | ⟨⟨i⟩⟩
        · rfl
        · change Fin 3 at i
          fin_cases i <;> rfl

    -- Choose the unary action together with its comparison after one extra input.
    have binaryComparison {x : C _⦋0⦌} (hx : overLM x (lmSeq 1)) :
        ∃ (m' : Cm _⦋0⦌) (φ : Edge x (cM m')), edgeOverLM φ (act 1) ∧
          ∀ (c' : Ca _⦋0⦌) (y : C _⦋0⦌) (a : Edge y (cA c')) (d : Edge y x),
            overLM y (lmSeq 2) → edgeOverLM a (projA 2 0) → cocartLM a →
            edgeOverLM d dropLeft → cocartLM d →
            ∃ (t : C _⦋0⦌) (ca : Edge t (cA c')) (cm : Edge t (cM m')) (ψ : Edge y t),
              overLM t (lmSeq 1) ∧ edgeOverLM ca (projA 1 0) ∧ cocartLM ca ∧
              edgeOverLM cm (projM 1) ∧ cocartLM cm ∧ edgeOverLM ψ actRight ∧
              Nonempty (Edge.CompStruct ψ ca a) ∧
              (∃ δ, Nonempty (Edge.CompStruct d φ δ) ∧ Nonempty (Edge.CompStruct ψ cm δ)) ∧
              ∀ N : Cm _⦋0⦌, HABook.compares q (cM N) ψ (act 1) (act 2) := by
      obtain ⟨c, m, u, v, hu, hcu, hv, hcv⟩ := reverseUnary hx
      obtain ⟨m', φ, hφ, H⟩ := hAction m c x u v hx hu hcu hv hcv
      refine ⟨m', φ, hφ, ?_⟩
      intro c' y a d hy ha hca hd hcd
      obtain ⟨t, ca, cm, ht, hta, hcta, htm, hctm⟩ :=
        assemblePair (nerveFiber_over (p := q) (M := objA) c') (nerveFiber_over (p := q) (M := objM) m')
      obtain ⟨δ, ⟨τ⟩⟩ := exists_compStruct d φ
      have hd' : EdgeOver q d dropLeft := hd
      have hφ' : EdgeOver q φ (act 1) := hφ
      obtain ⟨ψ, hψ, τa, τm⟩ := pairEdge actRight hy ht hta hcta htm hctm (da := a) (dm := δ)
        (by rw [rightA]; exact ha) (by rw [rightM]; exact hd'.comp τ hφ')
      refine ⟨t, ca, cm, ψ, ht, hta, hcta, htm, hctm, hψ, τa, ⟨δ, ⟨τ⟩, τm⟩, fun N ↦ ?_⟩
      exact H c' N y t a d ca cm ψ hy ht ha hca hd hcd hta hcta htm hctm hψ τa ⟨δ, ⟨τ⟩, τm⟩
    let chosen {S : LMObj} {x z : C _⦋0⦌} (g : S ⟶ objM) (d : Edge x z) :=
      ∃ (r : S ⟶ lmSeq 1) (w : C _⦋0⦌) (rx : Edge x w) (φ : Edge w z),
        r ≫ act 1 = g ∧ sameColor r ∧ IsCocartesianLift q rx r ∧ Nonempty (Edge.CompStruct rx φ d) ∧
        ∀ (c' : Ca _⦋0⦌) (y : C _⦋0⦌) (a : Edge y (cA c')) (l : Edge y w),
          overLM y (lmSeq 2) → edgeOverLM a (projA 2 0) → cocartLM a →
          edgeOverLM l dropLeft → cocartLM l →
          ∃ (t : C _⦋0⦌) (ca : Edge t (cA c')) (cm : Edge t z) (ψ : Edge y t),
            overLM t (lmSeq 1) ∧ edgeOverLM ca (projA 1 0) ∧ cocartLM ca ∧
            edgeOverLM cm (projM 1) ∧ cocartLM cm ∧ edgeOverLM ψ actRight ∧
            Nonempty (Edge.CompStruct ψ ca a) ∧
            (∃ δ, Nonempty (Edge.CompStruct l φ δ) ∧ Nonempty (Edge.CompStruct ψ cm δ)) ∧
            ∀ N : Cm _⦋0⦌, HABook.compares q (cM N) ψ (act 1) (act 2)
    have chooseAction {S : LMObj} (g : S ⟶ objM) {x : C _⦋0⦌} (hx : overLM x S)
        (ha : ∃! k, g.1.1.toFun (some k) = some ⟨0⟩ ∧ S.2 k = false) :
        ∃ (z : C _⦋0⦌) (d : Edge x z), edgeOverLM d g ∧ chosen g d := by
      obtain ⟨r, rfl, hr⟩ := unaryFactor g
      have hi : inert (lmProj.map r) := by
        refine HABook.inert_action_pair r.1.1 (act 1).1.1 (fun _ ↦ rfl) S.2 hr ?_
        rintro (_ | _)
        · exact ha
        · obtain ⟨v, hv, ho, _⟩ := (r ≫ act 1).2.2 ⟨0⟩ rfl
          refine ⟨v.1, ⟨v.2, hv⟩, ?_⟩
          rintro i ⟨he, hi⟩
          by_contra hne
          have hn : (⟨i, he⟩ : fiber (r ≫ act 1).1.1 ⟨0⟩) ≠ v :=
            fun h ↦ hne (congrArg (fun z : fiber (r ≫ act 1).1.1 ⟨0⟩ ↦ z.1) h)
          exact Bool.false_ne_true ((ho _ hn).symm.trans hi)
      obtain ⟨w, rx, hrx, hc⟩ := liftSpecified r hi hx
      have hrx' : EdgeOver q rx r := hrx
      obtain ⟨m, φ, hφ, H⟩ := binaryComparison hrx'.target
      obtain ⟨d, ⟨τ⟩⟩ := exists_compStruct rx φ
      exact ⟨_, d, hrx'.comp τ (show EdgeOver q φ (act 1) from hφ), r, w, rx, φ, rfl, hr,
        ⟨hrx, (inertLift hrx hc hi).1⟩, ⟨τ⟩, H⟩
    have chooseComponent {S T : LMObj} (b : S ⟶ T)
        (hb : ∀ j, ∃! k, b.1.1.toFun (some k) = some j ∧ S.2 k = false)
        {x : C _⦋0⦌} (hx : overLM x S) (i : ULift.{u} (Fin T.1.down)) :
        ∃ (z : C _⦋0⦌) (d : Edge x z), edgeOverLM d (b ≫ out T i) ∧
          (T.2 i = false → IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge)) ∧
          ∀ r : T ⟶ objM, lmProj.map r = FinitePointed.ρ (lmProj.obj T) i → chosen (b ≫ r) d := by
      cases hi : T.2 i with
      | false =>
        have aux (U : LMObj) (g : S ⟶ U) (h : U = assocToLM.obj ⟨1⟩) : HABook.liftsOperation q g := by
          subst U
          exact pureStage g
        obtain ⟨z, d, hd, hc⟩ := aux _ (b ≫ out T i) (Sigma.ext rfl
          (heq_of_eq (funext fun _ ↦ hi))) x hx
        refine ⟨z, d, hd, fun _ ↦ hc, fun r hr ↦ ?_⟩
        have hri : inert (lmProj.map r) := hr ▸ FinitePointed.isInert_ρ _ _
        have eq := inertColor (a := r) hri i ⟨0⟩ (by
          change (lmProj.map r).toFun _ = _
          rw [hr]; simp [FinitePointed.ρ])
        exact False.elim (Bool.false_ne_true (hi.symm.trans eq))
      | true =>
        have aux (U : LMObj) (o : T ⟶ U) (eq : U = objM) (ho : ComposableArrows.mk₁ (lmProj.map o) =
            ComposableArrows.mk₁ (FinitePointed.ρ (lmProj.obj T) i)) :
            ∃ (z : C _⦋0⦌) (d : Edge x z), edgeOverLM d (b ≫ o) ∧
              ∀ r : T ⟶ objM, lmProj.map r = FinitePointed.ρ (lmProj.obj T) i → chosen (b ≫ r) d := by
          subst U
          have ho' := mk₁_injective ho
          have h : ∃! k, (b ≫ o).1.1.toFun (some k) = some ⟨0⟩ ∧ S.2 k = false := by
            change ∃! k, (lmProj.map b ≫ lmProj.map o).toFun (some k) = some ⟨(0 : Fin 1)⟩ ∧ S.2 k = false
            rw [ho']
            exact (existsUnique_congr (fun k ↦ and_congr_left'
              (FinitePointed.comp_ρ_toFun_eq_some_iff (lmProj.map b) i ⟨0⟩ (some k)))).2 (hb i)
          obtain ⟨z, d, hd, H⟩ := chooseAction (b ≫ o) hx h
          refine ⟨z, d, hd, fun r hr ↦ ?_⟩
          have hin : inert (lmProj.map o) := by rw [ho']; exact FinitePointed.isInert_ρ _ _
          obtain rfl : r = o := mk₁_injective (uniqueImage o hin r
            (congrArg ComposableArrows.mk₁ (hr.trans ho'.symm)))
          exact H
        obtain ⟨z, d, hd, H⟩ := aux _ (out T i) (Sigma.ext rfl (heq_of_eq (funext fun _ ↦ hi))) rfl
        exact ⟨z, d, hd, fun h ↦ False.elim (Bool.false_ne_true h.symm), H⟩

    -- The second stage acts on the module slots simultaneously.
    have actionStage {S T : LMObj} (b : S ⟶ T)
        (hb : ∀ j, ∃! k, b.1.1.toFun (some k) = some j ∧ S.2 k = false) :
        HABook.liftsOperation q b := by
      intro x hx
      choose z d hd using chooseComponent b hb hx
      obtain ⟨y, e, c, he, hc, H⟩ := allProjections b hx d fun i ↦ (hd i).1
      have he' : EdgeOver q e b := he
      have hgood : goodAlgebras e he'.target := fun i hi ↦ H i ((hd i).2.1 hi)
      refine ⟨y, e, he, recognize he (algebraTest he' hgood) ?_⟩
      intro N g
      obtain ⟨n, s, hs, rfl⟩ := normalize g
      let h := s ≫ tensor n
      have hh : sameColor h := colorComp (inertColor hs) (tensorColor n)
      have wh : h ≫ act 1 = s ≫ act n := by unfold h; rw [Category.assoc, hTensorComp]
      obtain ⟨r, wr, hr⟩ := binaryFactor (b ≫ h)
      obtain ⟨v, u, hu, huc⟩ := blockStage r hr x hx
      have hi : inert (lmProj.map (h ≫ projM 1)) := by
        have hcol := colorComp hh (inertColor (a := projM 1) (projMInert 1))
        intro j
        obtain ⟨v, _, hv, _⟩ := (h ≫ projM 1).2.2 j rfl
        refine ⟨some v.1, v.2, ?_⟩
        rintro (_ | i) hi
        · exact False.elim (Option.some_ne_none j (hi.symm.trans (lmProj.map (h ≫ projM 1)).map_point))
        · have heq : (⟨i, hi⟩ : fiber (h ≫ projM 1).1.1 j) = v := by
            by_contra hne
            exact Bool.false_ne_true ((hv _ hne).symm.trans (hcol i j hi))
          exact congrArg some (congrArg (fun v : fiber (h ≫ projM 1).1.1 j ↦ v.1) heq)
      obtain ⟨i, hi'⟩ := HABook.unary_projection (lmProj.map (h ≫ projM 1)) hi
      have hci : EdgeOver q (c i) (h ≫ projM 1) := by
        refine HABook.edgeOver_of_uniqueImage lmProj _ he'.target ?_ (uniqueImage _ hi)
        rw [hi']
        exact edgeOverBase (hc i).1
      have hcc := (inertLift hci (hc i).2.1 hi).1
      obtain ⟨a, w, rx, φ, wa, ha, hrx, τφ, hφ⟩ := (hd i).2.2 _ hi'
      have wra : r ≫ dropLeft = a := by
        apply cancelAction _ _ (colorComp (a := r) hr (inertColor (a := dropLeft) hdropLeft)) ha
        rw [Category.assoc, ← rightM, ← Category.assoc, wr, Category.assoc, wa]
      have hrx' := hrx.1
      rw [← wra] at hrx'
      obtain ⟨rs, hrs, ⟨up⟩⟩ := HABook.factor_after_selection dropLeft ⟨hu, huc⟩ hrx'
      have hrsc := totalInert hrs hdropLeft ((isCocartesianEdge_iff_of_compStruct up huc).2 hrx.2)
      obtain ⟨z', dy, hdy, hdyc⟩ := pureStage (T := ⟨1⟩) (h ≫ projA 1 0) y he'.target
      obtain ⟨C', hC'⟩ := exists_nerveFiber_vertex (M := objA) hdy.target
      let da : Edge y (cA C') := dy.ofEq rfl hC'.symm
      have hda : IsCocartesianLift q da (h ≫ projA 1 0) := ⟨hdy, hdyc⟩
      obtain ⟨dx, ⟨ep⟩⟩ := exists_compStruct e da
      have hdxc := contractPure (U := ⟨1⟩) he' hgood hda ep
      have hdx := he'.comp ep hda.1
      rw [← Category.assoc, ← wr, Category.assoc, rightA] at hdx
      obtain ⟨pa, hpa, ⟨ua⟩⟩ := HABook.factor_after_selection (projA 2 0) ⟨hu, huc⟩ hdx
      have hpac := totalInert hpa (projAInert 2 0) ((isCocartesianEdge_iff_of_compStruct ua huc).2 hdxc)
      obtain ⟨t, ca, cm, D, ht, hca, hcca, hcm, hccm, hD, ta, tm, HD⟩ :=
        hφ C' v pa rs hu.target hpa hpac hrs hrsc
      obtain ⟨V, hV, ⟨va⟩, ⟨vm⟩⟩ := pairEdge h he'.target ht hca hcca hcm hccm
        (da := da) (dm := c i) hda.1 hci
      have hVc := twoProjections (blockStage h hh) hV hca hcca hcm hccm va vm hda.2 hcc
      have hz := nerveFiber_over (p := q) (M := objM) N
      have hU := HABook.exists_modulePrecomposition_of_cocartesian q (act 2) hz hu huc
      have hV' : EdgeOver q V h := hV
      have HV := HABook.exists_modulePrecomposition_of_cocartesian q (act 1) hz hV' hVc
      have w₀ : r ≫ act 2 = b ≫ (s ≫ act n) := by
        rw [← hcomp, ← Category.assoc, wr, Category.assoc, wh]
      rw [w₀] at hU
      rw [wh] at HV
      have faces := HABook.action_square_faces ep up ua va ta.some
        ⟨d i, τφ, (hc i).2.2⟩ tm vm
      let Z (j : ULift.{u} (Fin 2)) : C _⦋0⦌ := Fin.cases (cA C') (fun _ ↦ z i) j.down
      let legs (j : ULift.{u} (Fin 2)) : Edge t (Z j) :=
        Fin.cases (motive := fun k ↦ Edge t (Z ⟨k⟩)) ca (fun _ ↦ cm) j.down
      refine HABook.compares_of_projected_square (d := D) (v := V) he' hD hu hV'
        wh rfl hcomp w₀ hU HV (HD N) lmProj hSegal (congrArg lmProj.map wr.symm)
        (t := Z) (c := legs) ?_ ?_
      · rintro ⟨j⟩
        change Fin 2 at j
        fin_cases j
        · exact ⟨hprojA 1 0 ▸ edgeOverBase hca, hcca⟩
        · exact ⟨hprojM 1 ▸ edgeOverBase hcm, hccm⟩
      · rintro ⟨j⟩
        change Fin 2 at j
        fin_cases j
        · exact faces.1
        · exact faces.2

    -- Compose the two lifts for the prescribed ordered operation.
    refine HABook.isCocartesianFibration_of_liftsOperation q ?_
    intro S T f
    obtain ⟨R, a, b, rfl, ha, hb⟩ := factor f
    exact HABook.liftsOperation.comp q (blockStage a ha) (actionStage b hb)

end HABook
