module

public import HigherAlgebra.Operad.CommutativeAlgebraCoproducts.ShuffleCalculation
public import HigherAlgebra.Quasicategory.GeometricHomotopyMappingSpaces
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.FinitePointed.Zero
import HigherAlgebra.Pointed.ZeroMorphism
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianFamilies
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MappingSpacePullback
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.SimplicialSet.FullSubcomplexHomotopy
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.StrictRightMappingComposition
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import LeanFormalizations.Quasicategories.MappingSpacesKan

/-!
# Mapping-space comparisons on `CAlg(C)^⊗`

For a commutative algebra ∞-operad `D : CommutativeAlgebraOperad p`, this module proves the
mapping-space identities in the geometric homotopy category needed for the finite-coproduct
comparison:

* strict identification of mapping spaces in `D.fiber` with identity-morphism summands in
  `D.total` (`exists_fiber_mappingSpace_iso`);
* contractibility of the zero-morphism summand and the resulting equality of postcomposition
  by `allToOne ⟨n⟩` and `ρ ⟨n⟩ i` on `pointInclusion n i` (`postcompose_allToOne_eq_ρ`);
* cylinder naturality for the coherent functor `D.coherent` (`exists_liftLN_and_cylinder_nat`,
  `gamma_master_relation`) and pre/postcomposition exchange on summands.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.FinitePointed HigherAlgebra.Operad
open HigherAlgebra.Quasicategory HigherAlgebra.SimplicialSet Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianFibration homotopyEnrichmentEdge homotopyHomMap
  homotopyHomPostcompose homotopyHomPrecompose nerveEdge nerveVertex rightMappingSpaceHomotopyIso
  rightMappingSpaceHomotopyIso_naturality_assoc rightMappingSpaceHomotopyIso_postcompose
  rightMappingSpaceHomotopyIso_postcompose_assoc toSimplicialGeometricHomotopyCategory
  map_into_kan_eq_iff_homotopy_of_geometric_localization)
open HigherToposTheory.SimplicialMap (homotopyEnrichmentVertex)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  hasSimplicialHomotopyInverse_of_iso_square hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  kanComplex_pi rightMappingSpace rightMappingSpaceMap rightMappingSpaceVertexEquiv
  rightMappingSpace_kanComplex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CommutativeAlgebraCoproducts

namespace CommutativeAlgebraOperad

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "V" => homotopyEnrichmentVertex

variable {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}} (D : CommutativeAlgebraOperad p)

/-- The pullback square defining the fiber `D.fiber` over `⟨1⟩`. -/
private theorem fiber_isPullback :
    IsPullback D.fiberι (pullback.snd D.proj (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))))
      D.proj (SSet.const (nerveVertex (FinitePointed.obj.{u} 1)) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) :=
  IsPullback.of_hasPullback _ _

/-- Strict isomorphism identifying mapping spaces in `D.fiber` with the identity-morphism summand
of mapping spaces in `D.total`. -/
theorem exists_fiber_mappingSpace_iso (u v : D.fiber _⦋0⦌) :
    ∃ l : rightMappingSpace u v ⟶
        (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) u) (D.fiberι.app (op ⦋0⦌) v)
          (𝟙 (FinitePointed.obj 1)) : SSet.{u}),
      l ≫ (mappingSpaceOver D.proj _ _ (𝟙 (FinitePointed.obj 1))).ι =
        rightMappingSpaceMap D.fiberι u v ∧ IsIso l := by
  obtain ⟨hT⟩ := nonempty_isTerminal_rightMappingSpace_point
    ((pullback.snd D.proj (SSet.const (nerveVertex (FinitePointed.obj.{u} 1)))).app (op ⦋0⦌) u)
    ((pullback.snd D.proj (SSet.const (nerveVertex (FinitePointed.obj.{u} 1)))).app (op ⦋0⦌) v)
  refine exists_isIso_mappingSpaceOver_of_isPullback D.fiber_isPullback u v
    (𝟙 (FinitePointed.obj 1)) hT fun e ↦ ?_
  have hconst : (SSet.const (nerveVertex (FinitePointed.obj.{u} 1)) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}).app (op ⦋1⦌) e.edge =
      FinitePointed.nerve.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (nerveVertex (FinitePointed.obj.{u} 1)) := rfl
  rw [hconst, show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by
    ext k; fin_cases k <;> decide]
  exact nerve.σ₀_mk₀_eq (FinitePointed.obj 1)

/-- The zero-morphism summand `mappingSpaceOver D.proj (j₁ u) (j₁ v) zeroEndomorphism` is homotopy
equivalent to `Δ[0]`. -/
private theorem hasSimplicialHomotopyInverse_from_zeroEndomorphism [C.Quasicategory]
    (hp : IsInfinityOperad p) (hp' : IsCocartesianFibration p) (u v : D.fiber _⦋0⦌) :
    HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from
      (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) u) (D.fiberι.app (op ⦋0⦌) v)
        zeroEndomorphism.{u} : SSet.{u})) := by
  let : InnerFibration D.proj :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory D.proj).2 inferInstance
  let : D.fiber.Quasicategory := D.fiber_quasicategory
  let toZero : FinitePointed.obj.{u} 1 ⟶ FinitePointed.obj 0 :=
    FinitePointed.zero_isZero_obj.isTerminal.from _
  let fromZero : FinitePointed.obj.{u} 0 ⟶ FinitePointed.obj 1 := allToOne (FinitePointed.obj 0)
  have hfac : toZero ≫ fromZero = zeroEndomorphism.{u} := by
    apply Pointed.Hom.ext; funext x
    cases x with
    | none => exact (toZero ≫ fromZero).map_point.trans zeroEndomorphism.map_point.symm
    | some j =>
      have hnone : toZero.toFun (some j) = none := by
        cases h : toZero.toFun (some j) with
        | none => rfl
        | some k => exact k.down.elim0
      change fromZero.toFun (toZero.toFun (some j)) = none
      rw [hnone]; exact fromZero.map_point
  obtain ⟨z₀, e₀, he₀⟩ := exists_cocartesian_edge D.isCocartesianFibration
    (nerve.edgeMk toZero) (D.fiberι_proj u)
  have he₀' : IsCocartesianLift D.proj e₀ toZero := he₀
  obtain ⟨w, e₁w, he₁w⟩ := exists_cocartesian_edge D.isCocartesianFibration
    (nerve.edgeMk fromZero) he₀'.1.target
  have he₁w' : IsCocartesianLift D.proj e₁w fromZero := he₁w
  obtain ⟨u₀, hu₀_eq⟩ := exists_nerveFiber_vertex (p := D.proj) he₁w'.1.target
  let e₁ : Edge z₀ (D.fiberι.app (op ⦋0⦌) u₀) :=
    Edge.mk e₁w.edge e₁w.src_eq (e₁w.tgt_eq.trans hu₀_eq.symm)
  have he₁ : IsCocartesianLift D.proj e₁ fromZero := he₁w'
  have hu₀Init : LeanFormalizations.Quasicategories.IsInitial D.fiber u₀ :=
    D.isInitial_of_isCocartesianEdge_unit hp hp' e₁ he₁.1 he₁.2
  have hwc : LeanFormalizations.Quasicategories.IsWeaklyContractible (rightMappingSpace u₀ v) :=
    Pointed.isWeaklyContractible_rightMappingSpace_of_isInitial hu₀Init v
  have := rightMappingSpace_kanComplex u₀ v
  have hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (terminal.from (rightMappingSpace u₀ v)) :=
    (LeanFormalizations.Quasicategories.isWeaklyContractible_iff_rlp_monomorphisms _).1 hwc
  have hTerm₀ : HasSimplicialHomotopyInverse
      (stdSimplex.isTerminalObj₀.from (rightMappingSpace u₀ v)) := by
    let e := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀.{u}
    rw [show stdSimplex.isTerminalObj₀.from (rightMappingSpace u₀ v) =
        terminal.from (rightMappingSpace u₀ v) ≫ e.hom from stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (MorphismProperty.comp_mem _ _ _ hrlp (MorphismProperty.of_isIso _ e.hom))
  obtain ⟨l₀, -, _⟩ := D.exists_fiber_mappingSpace_iso u₀ v
  obtain ⟨φ₁, -, hφ₁⟩ := exists_cocartesianPrecomposition_eq he₁ (𝟙 (FinitePointed.obj 1))
    (Category.comp_id fromZero) (D.fiberι_proj v)
  obtain ⟨φ₀, -, hφ₀⟩ := exists_cocartesianPrecomposition_eq he₀' fromZero hfac (D.fiberι_proj v)
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  rw [← isIso_toSimplicialGeometricHomotopyCategory_map_iff] at hTerm₀ hφ₁ hφ₀ ⊢
  have hcomp : (Q).map (l₀ ≫ φ₁ ≫ φ₀) ≫ (Q).map (stdSimplex.isTerminalObj₀.from _) =
      (Q).map (stdSimplex.isTerminalObj₀.from (rightMappingSpace u₀ v)) := by
    rw [← Functor.map_comp]
    exact congrArg (Q).map (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have : IsIso ((Q).map (l₀ ≫ φ₁ ≫ φ₀)) := by
    rw [Functor.map_comp, Functor.map_comp]; infer_instance
  have : IsIso ((Q).map (l₀ ≫ φ₁ ≫ φ₀) ≫ (Q).map (stdSimplex.isTerminalObj₀.from _)) :=
    hcomp.symm ▸ hTerm₀
  exact IsIso.of_isIso_comp_left ((Q).map (l₀ ≫ φ₁ ≫ φ₀)) _

/-- Given a composable pair in `N(Fin∗)` with composite `𝟙 ⟨1⟩`, the coherent functor at `x`
produces a triangle in `D.total` whose long edge is `Edge.id (j₁ x)`. -/
private theorem coherent_compStruct_id (x : D.fiber _⦋0⦌) {K : FinitePointed.{u}}
    (g₁ : FinitePointed.obj 1 ⟶ K) (g₂ : K ⟶ FinitePointed.obj 1)
    (h : g₁ ≫ g₂ = 𝟙 (FinitePointed.obj 1)) :
    Nonempty (Edge.CompStruct
      (Edge.mk (D.coherentEdge x g₁).edge
        ((D.coherentEdge x g₁).src_eq.trans (D.coherentVertex_one x))
        (D.coherentEdge x g₁).tgt_eq)
      (D.coherentEdgeToFiber x g₂)
      (Edge.id (D.fiberι.app (op ⦋0⦌) x))) := by
  let Lx : FinitePointed.nerve.{u} ⟶ D.total := lift (SSet.const x) (𝟙 _) ≫ D.coherent
  have hLx_one : Lx.app (op ⦋0⦌) (nerveVertex (FinitePointed.obj.{u} 1)) =
      D.fiberι.app (op ⦋0⦌) x := by
    refine Eq.trans ?_ (D.coherentVertex_one x)
    rw [← SSet.yonedaEquiv_const (Lx.app (op ⦋0⦌) _), ← SSet.const_comp]
    dsimp only [Lx, CommutativeAlgebraOperad.coherentVertex]
    rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  obtain ⟨hcomp_nerve⟩ := (nerve.nonempty_compStruct_iff g₁ g₂ (𝟙 (FinitePointed.obj 1))).2 h
  let τ := hcomp_nerve.map Lx
  have hmap_edge {M₁ M₂ : FinitePointed.{u}} (f : M₁ ⟶ M₂) :
      ((nerve.edgeMk f).map Lx).edge = (D.coherentEdge x f).edge := by
    change Lx.app (op ⦋1⦌) (ComposableArrows.mk₁ f) = _
    have hs : SSet.yonedaEquiv (nerveEdge f) = ComposableArrows.mk₁ f := by
      let s : FinitePointed.nerve.{u} _⦋1⦌ := ComposableArrows.mk₁ f
      exact Equiv.apply_symm_apply SSet.yonedaEquiv s
    rw [← hs, ← SSet.yonedaEquiv_comp]
    dsimp only [Lx, CommutativeAlgebraOperad.coherentEdge]
    rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
    rfl
  have hmap_id : ((nerve.edgeMk (𝟙 (FinitePointed.obj 1))).map Lx).edge =
      (Edge.id (D.fiberι.app (op ⦋0⦌) x)).edge := by
    have h1 : (nerve.edgeMk (𝟙 (FinitePointed.obj 1))).edge =
        (Edge.id (nerveVertex (FinitePointed.obj.{u} 1))).edge :=
      (nerve.σ₀_mk₀_eq (FinitePointed.obj 1)).symm
    have h2 : ((nerve.edgeMk (𝟙 (FinitePointed.obj 1))).map Lx).edge =
        ((Edge.id (nerveVertex (FinitePointed.obj.{u} 1))).map Lx).edge :=
      congrArg (Lx.app (op ⦋1⦌)) h1
    rw [h2, Edge.map_id, hLx_one]
  exact ⟨Edge.CompStruct.mk τ.simplex
    (τ.d₂.trans (hmap_edge g₁)) (τ.d₀.trans (hmap_edge g₂)) (τ.d₁.trans hmap_id)⟩

/-- On `mappingSpaceOver D.proj (j₁ u) (L(x, ⟨n⟩)) (pointInclusion n i)`, postcomposition with
`L(x, allToOne ⟨n⟩)` equals postcomposition with `L(x, ρ ⟨n⟩ i)` in the geometric homotopy
category. -/
theorem postcompose_allToOne_eq_ρ [C.Quasicategory]
    (hp : IsInfinityOperad p) (hp' : IsCocartesianFibration p) (n : ℕ)
    (u x : D.fiber _⦋0⦌) (i : ULift.{u} (Fin n)) :
    (Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := pointInclusion n i)
        (D.fiberι.app (op ⦋0⦌) u) (D.coherentEdgeToFiber x (allToOne (FinitePointed.obj n)))
        (D.coherentEdgeToFiber_over x (allToOne (FinitePointed.obj n)))
        (pointInclusion_comp_allToOne n i)) =
      (Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := pointInclusion n i)
        (D.fiberι.app (op ⦋0⦌) u) (D.coherentEdgeToFiber x (ρ (FinitePointed.obj n) i))
        (D.coherentEdgeToFiber_over x (ρ (FinitePointed.obj n) i))
        (pointInclusion_comp_ρ_self n i)) := by
  let N := FinitePointed.obj.{u} n
  let ju := D.fiberι.app (op ⦋0⦌) u
  let jx := D.fiberι.app (op ⦋0⦌) x
  let LxN := D.coherentVertex x N
  let cU : Edge jx LxN :=
    Edge.mk (D.coherentEdge x (pointInclusion n i)).edge
      ((D.coherentEdge x (pointInclusion n i)).src_eq.trans (D.coherentVertex_one x))
      (D.coherentEdge x (pointInclusion n i)).tgt_eq
  have hcU_over : EdgeOver D.proj cU (pointInclusion n i) :=
    D.coherentEdge_over x (pointInclusion n i)
  let cM := D.coherentEdgeToFiber x (allToOne N)
  let cρ (k : ULift.{u} (Fin n)) := D.coherentEdgeToFiber x (ρ N k)
  let pU := mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 (FinitePointed.obj 1))
    ju cU hcU_over (Category.id_comp (pointInclusion n i))
  let pM := mappingSpaceOverPostcompose (p := D.proj) (f := pointInclusion n i)
    ju cM (D.coherentEdgeToFiber_over x (allToOne N)) (pointInclusion_comp_allToOne n i)
  let pρ := mappingSpaceOverPostcompose (p := D.proj) (f := pointInclusion n i)
    ju (cρ i) (D.coherentEdgeToFiber_over x (ρ N i)) (pointInclusion_comp_ρ_self n i)
  have hcomp_id {g : N ⟶ FinitePointed.obj 1}
      (hg : pointInclusion n i ≫ g = 𝟙 (FinitePointed.obj 1)) :
      (Q).map (pU ≫ mappingSpaceOverPostcompose (p := D.proj) (f := pointInclusion n i)
        ju (D.coherentEdgeToFiber x g) (D.coherentEdgeToFiber_over x g) hg) = 𝟙 _ := by
    have h1 := nonempty_homotopy_mappingSpaceOverPostcompose_comp (p := D.proj) ju
      (D.coherent_compStruct_id x (pointInclusion n i) g hg).some hcU_over
      (D.coherentEdgeToFiber_over x g) (EdgeOver.id (D.fiberι_proj x))
      (Category.id_comp (pointInclusion n i)) hg (Category.comp_id _)
    have h2 : Nonempty (SSet.Homotopy
        (mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 (FinitePointed.obj 1))
          ju (Edge.id jx) (EdgeOver.id (D.fiberι_proj x)) (Category.comp_id _)) (𝟙 _)) := by
      apply nonempty_homotopy_of_comp_ι
      rw [mappingSpaceOverPostcompose_ι, Category.id_comp]
      have := rightMappingSpace_kanComplex ju jx
      rw [← HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy, Functor.map_comp,
        HigherToposTheory.rightMappingSpacePostcompose_id_in_homotopyCategory ju jx,
        Category.comp_id]
    rw [← CategoryTheory.Functor.map_id]
    exact ((map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2 h1).trans
      ((map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2 h2)
  have hUM : (Q).map pU ≫ (Q).map pM = 𝟙 _ := by
    rw [← Functor.map_comp]; exact hcomp_id (pointInclusion_comp_allToOne n i)
  have hUρ : (Q).map pU ≫ (Q).map pρ = 𝟙 _ := by
    rw [← Functor.map_comp]; exact hcomp_id (pointInclusion_comp_ρ_self n i)
  have hSegal := (isMappingSpaceProduct_iff
    (fun k ↦ D.coherentEdgeToFiber_over x (ρ N k))).1
    (D.isInfinityOperad.2.1 (FinitePointed.obj 1) N (pointInclusion n i) ju LxN
      (D.fiberι_proj u) (D.coherentVertex_proj x N) (fun _ ↦ jx) cρ
      fun k ↦ D.coherentEdgeToFiber_isCocartesianLift hp hp' x (ρ N k) (isInert_ρ N k))
  let B : ULift.{u} (Fin n) → SSet.{u} :=
    fun k ↦ (mappingSpaceOver D.proj ju jx (pointInclusion n i ≫ ρ N k) : SSet.{u})
  have hproj : HasSimplicialHomotopyInverse (Pi.π B i) := by
    have : (Δ[0] : SSet.{u}).KanComplex :=
      LeanFormalizations.Quasicategories.kanComplex_standardPoint
    refine hasSimplicialHomotopyInverse_pi_proj i fun k hk ↦ ?_
    let iso := mappingSpaceOverEqToIso D.proj ju jx (pointInclusion_comp_ρ_ne hk.symm)
    exact hasSimplicialHomotopyInverse_of_iso_square _ _ iso.inv (𝟙 _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (D.hasSimplicialHomotopyInverse_from_zeroEndomorphism hp hp' u x)
  have : (∏ᶜ B).KanComplex := kanComplex_pi B fun _ ↦ inferInstance
  have : IsIso ((Q).map (Pi.lift fun k ↦
      mappingSpaceOverPostcompose (p := D.proj) (f := pointInclusion n i) ju (cρ k)
        (D.coherentEdgeToFiber_over x (ρ N k)) rfl)) :=
    (isIso_toSimplicialGeometricHomotopyCategory_map_iff _).2 hSegal
  have : IsIso ((Q).map (Pi.π B i)) :=
    (isIso_toSimplicialGeometricHomotopyCategory_map_iff _).2 hproj
  have hpρ_fac : pρ = (Pi.lift fun k ↦
      mappingSpaceOverPostcompose (p := D.proj) (f := pointInclusion n i) ju (cρ k)
        (D.coherentEdgeToFiber_over x (ρ N k)) rfl) ≫
      Pi.π B i ≫ (mappingSpaceOverEqToIso D.proj ju jx (pointInclusion_comp_ρ_self n i)).hom := by
    rw [← cancel_mono (mappingSpaceOver D.proj ju jx (𝟙 (FinitePointed.obj 1))).ι,
      Category.assoc, Category.assoc, mappingSpaceOverEqToIso_hom_ι,
      Limits.Pi.lift_comp_π_assoc, mappingSpaceOverPostcompose_ι, mappingSpaceOverPostcompose_ι]
  have hpρ_iso : IsIso ((Q).map pρ) := by
    rw [hpρ_fac, Functor.map_comp, Functor.map_comp]; infer_instance
  have hpU_iso : IsIso ((Q).map pU) := by
    rw [show (Q).map pU = inv ((Q).map pρ) from
      (cancel_mono ((Q).map pρ)).1 (by rw [hUρ, IsIso.inv_hom_id])]
    infer_instance
  exact (cancel_epi ((Q).map pU)).1 (hUM.trans hUρ.symm)

/-- Lift `rightMappingSpaceMap LN u v` into `mappingSpaceOver D.proj u' v' (𝟙 ⟨n⟩)` and record
cylinder naturality for `D.coherent` along any morphism `g : ⟨n⟩ ⟶ ⟨1⟩`. -/
theorem exists_liftLN_and_cylinder_nat (n : ℕ) (u v : D.fiber _⦋0⦌)
    {u' v' : D.total _⦋0⦌}
    (hu' : (lift (𝟙 D.fiber) (SSet.const (nerveVertex (FinitePointed.obj n))) ≫
      D.coherent).app (op ⦋0⦌) u = u')
    (hv' : (lift (𝟙 D.fiber) (SSet.const (nerveVertex (FinitePointed.obj n))) ≫
      D.coherent).app (op ⦋0⦌) v = v') :
    let : D.fiber.Quasicategory := D.fiber_quasicategory
    ∃ liftLN : rightMappingSpace u v ⟶
        (mappingSpaceOver D.proj u' v' (𝟙 (FinitePointed.obj n)) : SSet.{u}),
      ∀ (g : FinitePointed.obj n ⟶ FinitePointed.obj 1)
        (eu : Edge u' (D.fiberι.app (op ⦋0⦌) u)) (ev : Edge v' (D.fiberι.app (op ⦋0⦌) v)),
        SSet.yonedaEquiv.symm eu.edge = lift (SSet.const u) (nerveEdge g) ≫ D.coherent →
        SSet.yonedaEquiv.symm ev.edge = lift (SSet.const v) (nerveEdge g) ≫ D.coherent →
        (Q).map liftLN ≫ (Q).map (mappingSpaceOver D.proj u' v' (𝟙 (FinitePointed.obj n))).ι ≫
            (rightMappingSpaceHomotopyIso u' v').hom ≫
            homotopyHomPostcompose (V D.total u') (homotopyEnrichmentEdge ev) =
          (Q).map (rightMappingSpaceMap D.fiberι u v) ≫
            (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) u)
              (D.fiberι.app (op ⦋0⦌) v)).hom ≫
            homotopyHomPrecompose (homotopyEnrichmentEdge eu)
              (V D.total (D.fiberι.app (op ⦋0⦌) v)) := by
  let : D.fiber.Quasicategory := D.fiber_quasicategory
  let N := FinitePointed.obj.{u} n
  let LN : D.fiber ⟶ D.total := lift (𝟙 D.fiber) (SSet.const (nerveVertex N)) ≫ D.coherent
  change LN.app (op ⦋0⦌) u = u' at hu'
  change LN.app (op ⦋0⦌) v = v' at hv'
  subst hu' hv'
  have hLN_proj : LN ≫ D.proj = SSet.const (nerveVertex N) := by
    dsimp only [LN]; rw [Category.assoc, D.coherent_proj, lift_snd]
  let liftLN : rightMappingSpace u v ⟶
      (mappingSpaceOver D.proj (LN.app (op ⦋0⦌) u) (LN.app (op ⦋0⦌) v) (𝟙 N) : SSet.{u}) :=
    Subcomplex.lift (rightMappingSpaceMap LN u v)
      (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun s ↦ by
        change EdgeOver D.proj (rightMappingSpaceVertexEquiv _ _
          ((rightMappingSpaceMap LN u v).app (op ⦋0⦌) s)) (𝟙 N)
        rw [HigherToposTheory.StrictCompositeObstruction.vertexEquiv_map]
        change D.proj.app (op ⦋1⦌) (LN.app (op ⦋1⦌) (rightMappingSpaceVertexEquiv u v s).edge) =
          ComposableArrows.mk₁ (𝟙 N)
        refine (ConcreteCategory.congr_hom (congr_app hLN_proj (op ⦋1⦌)) _).trans ?_
        change FinitePointed.nerve.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
            (nerveVertex N) = ComposableArrows.mk₁ (𝟙 N)
        rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by
          ext k; fin_cases k <;> decide]
        exact nerve.σ₀_mk₀_eq N)
  refine ⟨liftLN, fun g eu ev heu hev ↦ ?_⟩
  let Hg : D.fiber ⊗ Δ[1] ⟶ D.total := (𝟙 D.fiber ⊗ₘ nerveEdge g) ≫ D.coherent
  have hHg₀ : ι₀ ≫ Hg = LN := by
    dsimp only [Hg, LN]
    rw [← Category.assoc]
    refine congrArg (· ≫ D.coherent) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, tensorHom_snd, ι₀_snd_assoc, lift_snd]
      rw [show SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
          stdSimplex.isTerminalObj₀.from D.fiber ≫ stdSimplex.δ (1 : Fin 2) by
        rw [stdSimplex.δ_one_eq_const, SSet.comp_const], Category.assoc, δ_one_nerveEdge,
        SSet.comp_const]
  have hHg₁ : ι₁ ≫ Hg = D.fiberι := by
    rw [← D.coherent_one]; dsimp only [Hg]; rw [← Category.assoc]
    refine congrArg (· ≫ D.coherent) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, tensorHom_snd, ι₁_snd_assoc, lift_snd]
      rw [show SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
          stdSimplex.isTerminalObj₀.from D.fiber ≫ stdSimplex.δ (0 : Fin 2) by
        rw [stdSimplex.δ_zero_eq_const, SSet.comp_const], Category.assoc, δ_zero_nerveEdge,
        SSet.comp_const]
  have hHg_vert (w : D.fiber _⦋0⦌) :
      lift (SSet.const w) (𝟙 Δ[1]) ≫ Hg = lift (SSet.const w) (nerveEdge g) ≫ D.coherent := by
    dsimp only [Hg]; rw [← Category.assoc]
    refine congrArg (· ≫ D.coherent) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hnat := homotopyHomMap_cylinder_naturality Hg LN D.fiberι u v
    hHg₀ hHg₁ eu ev ((hHg_vert u).trans heu.symm) ((hHg_vert v).trans hev.symm)
  rw [← Functor.map_comp_assoc, Subcomplex.lift_ι, rightMappingSpaceHomotopyIso_naturality_assoc,
    hnat, ← rightMappingSpaceHomotopyIso_naturality_assoc D.fiberι u v]

/-- Exchange between postcomposition by `d : z₀ ⟶ z₁` and precomposition by `e : x₀ ⟶ y₀` on
mapping-space summands in `D.total`. -/
theorem postcompose_precompose_exchange {K₀ K₁ K₂ K₃ : FinitePointed.{u}}
    {x₀ y₀ z₀ z₁ : D.total _⦋0⦌} {e : Edge x₀ y₀} {f : K₁ ⟶ K₂} {g : K₂ ⟶ K₃}
    {af : K₀ ⟶ K₂} {fg : K₁ ⟶ K₃} {afg : K₀ ⟶ K₃} {d : Edge z₀ z₁}
    (hd : EdgeOver D.proj d g) (hw₂ : f ≫ g = fg) (hw₃ : af ≫ g = afg)
    (uG : (mappingSpaceOver D.proj y₀ z₁ fg : SSet.{u}) ⟶
      (mappingSpaceOver D.proj x₀ z₁ afg : SSet.{u}))
    (huG : (Q).map uG ≫ (Q).map (mappingSpaceOver D.proj x₀ z₁ afg).ι ≫
        (rightMappingSpaceHomotopyIso x₀ z₁).hom =
      (Q).map (mappingSpaceOver D.proj y₀ z₁ fg).ι ≫
        (rightMappingSpaceHomotopyIso y₀ z₁).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e) (V D.total z₁))
    (uF : (mappingSpaceOver D.proj y₀ z₀ f : SSet.{u}) ⟶
      (mappingSpaceOver D.proj x₀ z₀ af : SSet.{u}))
    (huF : (Q).map uF ≫ (Q).map (mappingSpaceOver D.proj x₀ z₀ af).ι ≫
        (rightMappingSpaceHomotopyIso x₀ z₀).hom =
      (Q).map (mappingSpaceOver D.proj y₀ z₀ f).ι ≫
        (rightMappingSpaceHomotopyIso y₀ z₀).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e) (V D.total z₀)) :
    (Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := f) y₀ d hd hw₂) ≫ (Q).map uG =
      (Q).map uF ≫ (Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := af) x₀ d hd hw₃) := by
  apply cancel_mono_mappingSpaceOver_ι
  have hexch :
      homotopyHomPostcompose (V D.total y₀) (homotopyEnrichmentEdge d) ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e) (V D.total z₁) =
        homotopyHomPrecompose (homotopyEnrichmentEdge e) (V D.total z₀) ≫
          homotopyHomPostcompose (V D.total x₀) (homotopyEnrichmentEdge d) :=
    homotopyHomPostcompose_precompose_exchange e d
  calc
    ((Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := f) y₀ d hd hw₂) ≫ (Q).map uG) ≫
        (Q).map (mappingSpaceOver D.proj x₀ z₁ afg).ι ≫
        (rightMappingSpaceHomotopyIso x₀ z₁).hom
      = ((Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := f) y₀ d hd hw₂) ≫
          (Q).map (mappingSpaceOver D.proj y₀ z₁ fg).ι) ≫
          (rightMappingSpaceHomotopyIso y₀ z₁).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e) (V D.total z₁) := by
            rw [Category.assoc, Category.assoc, huG]
    _ = (Q).map (mappingSpaceOver D.proj y₀ z₀ f).ι ≫
          (rightMappingSpaceHomotopyIso y₀ z₀).hom ≫
          homotopyHomPostcompose (V D.total y₀) (homotopyEnrichmentEdge d) ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e) (V D.total z₁) := by
            rw [← Functor.map_comp, mappingSpaceOverPostcompose_ι, Functor.map_comp,
              Category.assoc, rightMappingSpaceHomotopyIso_postcompose_assoc]
    _ = ((Q).map (mappingSpaceOver D.proj y₀ z₀ f).ι ≫
          (rightMappingSpaceHomotopyIso y₀ z₀).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e) (V D.total z₀)) ≫
          homotopyHomPostcompose (V D.total x₀) (homotopyEnrichmentEdge d) := by
            rw [hexch]; simp only [Category.assoc]
    _ = (Q).map uF ≫ (Q).map (mappingSpaceOver D.proj x₀ z₀ af).ι ≫
          ((rightMappingSpaceHomotopyIso x₀ z₀).hom ≫
            homotopyHomPostcompose (V D.total x₀) (homotopyEnrichmentEdge d)) := by
            rw [← huF]; simp only [Category.assoc]
    _ = ((Q).map uF ≫
          (Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := af) x₀ d hd hw₃)) ≫
          (Q).map (mappingSpaceOver D.proj x₀ z₁ afg).ι ≫
          (rightMappingSpaceHomotopyIso x₀ z₁).hom := by
            have hι := congrArg (Q).map
              (mappingSpaceOverPostcompose_ι (p := D.proj) (f := af) x₀ d hd hw₃)
            rw [Functor.map_comp, Functor.map_comp] at hι
            rw [← rightMappingSpaceHomotopyIso_postcompose,
              ← Category.assoc ((Q).map (mappingSpaceOver D.proj x₀ z₀ af).ι), ← hι]
            simp only [Category.assoc]

/-- Composing two precomposition equations on mapping-space summands in `D.total`. -/
theorem precompose_comp_over {K₀ K₁ K₂ : FinitePointed.{u}}
    {x₀ x₁ x₂ y : D.total _⦋0⦌} {e₁ : Edge x₁ x₂} {e₂ : Edge x₀ x₁}
    {f₂ : K₂ ⟶ FinitePointed.obj 1} {f₁ : K₁ ⟶ FinitePointed.obj 1}
    {f₀ : K₀ ⟶ FinitePointed.obj 1}
    {m₁ : (mappingSpaceOver D.proj x₂ y f₂ : SSet.{u}) ⟶
      (mappingSpaceOver D.proj x₁ y f₁ : SSet.{u})}
    {m₂ : (mappingSpaceOver D.proj x₁ y f₁ : SSet.{u}) ⟶
      (mappingSpaceOver D.proj x₀ y f₀ : SSet.{u})}
    (hm₁ : (Q).map m₁ ≫ (Q).map (mappingSpaceOver D.proj x₁ y f₁).ι ≫
        (rightMappingSpaceHomotopyIso x₁ y).hom =
      (Q).map (mappingSpaceOver D.proj x₂ y f₂).ι ≫
        (rightMappingSpaceHomotopyIso x₂ y).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e₁) (V D.total y))
    (hm₂ : (Q).map m₂ ≫ (Q).map (mappingSpaceOver D.proj x₀ y f₀).ι ≫
        (rightMappingSpaceHomotopyIso x₀ y).hom =
      (Q).map (mappingSpaceOver D.proj x₁ y f₁).ι ≫
        (rightMappingSpaceHomotopyIso x₁ y).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e₂) (V D.total y)) :
    ((Q).map m₁ ≫ (Q).map m₂) ≫ (Q).map (mappingSpaceOver D.proj x₀ y f₀).ι ≫
        (rightMappingSpaceHomotopyIso x₀ y).hom =
      (Q).map (mappingSpaceOver D.proj x₂ y f₂).ι ≫
        (rightMappingSpaceHomotopyIso x₂ y).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e₁) (V D.total y) ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e₂) (V D.total y) := by
  calc
    ((Q).map m₁ ≫ (Q).map m₂) ≫ (Q).map (mappingSpaceOver D.proj x₀ y f₀).ι ≫
        (rightMappingSpaceHomotopyIso x₀ y).hom
      = (Q).map m₁ ≫ ((Q).map m₂ ≫ (Q).map (mappingSpaceOver D.proj x₀ y f₀).ι ≫
          (rightMappingSpaceHomotopyIso x₀ y).hom) := by simp only [Category.assoc]
    _ = ((Q).map m₁ ≫ (Q).map (mappingSpaceOver D.proj x₁ y f₁).ι ≫
          (rightMappingSpaceHomotopyIso x₁ y).hom) ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e₂) (V D.total y) := by
            rw [hm₂]; simp only [Category.assoc]
    _ = (Q).map (mappingSpaceOver D.proj x₂ y f₂).ι ≫
          (rightMappingSpaceHomotopyIso x₂ y).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e₁) (V D.total y) ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e₂) (V D.total y) := by
            rw [hm₁]; simp only [Category.assoc]

/-- Master cylinder-naturality identity for `γ = Q.map (inv lP ≫ liftLN ≫ alphaMap)` and any
`g : ⟨n⟩ ⟶ ⟨1⟩`. -/
theorem gamma_master_relation {n : ℕ} {a : ULift.{u} (Fin n) → D.fiber _⦋0⦌}
    (S : D.CoproductSetup n a) (x : D.fiber _⦋0⦌)
    (lP : rightMappingSpace S.P x ⟶
      (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) S.P) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1)) : SSet.{u}))
    [IsIso lP]
    (hlP_ι : lP ≫ (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) S.P)
        (D.fiberι.app (op ⦋0⦌) x) (𝟙 (FinitePointed.obj 1))).ι =
      rightMappingSpaceMap D.fiberι S.P x)
    (liftLN : rightMappingSpace S.P x ⟶
      (mappingSpaceOver D.proj (D.coherentVertex S.P (FinitePointed.obj n))
        (D.coherentVertex x (FinitePointed.obj n)) (𝟙 (FinitePointed.obj n)) : SSet.{u}))
    (hCyl : ∀ (g : FinitePointed.obj n ⟶ FinitePointed.obj 1)
      (eu : Edge (D.coherentVertex S.P (FinitePointed.obj n)) (D.fiberι.app (op ⦋0⦌) S.P))
      (ev : Edge (D.coherentVertex x (FinitePointed.obj n)) (D.fiberι.app (op ⦋0⦌) x)),
      SSet.yonedaEquiv.symm eu.edge = lift (SSet.const S.P) (nerveEdge g) ≫ D.coherent →
      SSet.yonedaEquiv.symm ev.edge = lift (SSet.const x) (nerveEdge g) ≫ D.coherent →
      (Q).map liftLN ≫
        (Q).map (mappingSpaceOver D.proj (D.coherentVertex S.P (FinitePointed.obj n))
          (D.coherentVertex x (FinitePointed.obj n)) (𝟙 (FinitePointed.obj n))).ι ≫
        (rightMappingSpaceHomotopyIso (D.coherentVertex S.P (FinitePointed.obj n))
          (D.coherentVertex x (FinitePointed.obj n))).hom ≫
        homotopyHomPostcompose (V D.total (D.coherentVertex S.P (FinitePointed.obj n)))
          (homotopyEnrichmentEdge ev) =
      (Q).map (rightMappingSpaceMap D.fiberι S.P x) ≫
        (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) S.P)
          (D.fiberι.app (op ⦋0⦌) x)).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge eu)
          (V D.total (D.fiberι.app (op ⦋0⦌) x)))
    (alphaMap : (mappingSpaceOver D.proj (D.coherentVertex S.P (FinitePointed.obj n))
        (D.coherentVertex x (FinitePointed.obj n)) (𝟙 (FinitePointed.obj n)) : SSet.{u}) ⟶
      (mappingSpaceOver D.proj S.Y (D.coherentVertex x (FinitePointed.obj n))
        (𝟙 (FinitePointed.obj n)) : SSet.{u}))
    (halphaMap : (Q).map alphaMap ≫
        (Q).map (mappingSpaceOver D.proj S.Y (D.coherentVertex x (FinitePointed.obj n))
          (𝟙 (FinitePointed.obj n))).ι ≫
        (rightMappingSpaceHomotopyIso S.Y (D.coherentVertex x (FinitePointed.obj n))).hom =
      (Q).map (mappingSpaceOver D.proj (D.coherentVertex S.P (FinitePointed.obj n))
          (D.coherentVertex x (FinitePointed.obj n)) (𝟙 (FinitePointed.obj n))).ι ≫
        (rightMappingSpaceHomotopyIso (D.coherentVertex S.P (FinitePointed.obj n))
          (D.coherentVertex x (FinitePointed.obj n))).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge S.alpha)
          (V D.total (D.coherentVertex x (FinitePointed.obj n))))
    (g : FinitePointed.obj n ⟶ FinitePointed.obj 1) :
    (Q).map (inv lP ≫ liftLN ≫ alphaMap) ≫
        (Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 (FinitePointed.obj n)) S.Y
          (D.coherentEdgeToFiber x g) (D.coherentEdgeToFiber_over x g) (Category.id_comp g)) ≫
        (Q).map (mappingSpaceOver D.proj S.Y (D.fiberι.app (op ⦋0⦌) x) g).ι ≫
        (rightMappingSpaceHomotopyIso S.Y (D.fiberι.app (op ⦋0⦌) x)).hom =
      (Q).map (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) S.P) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1))).ι ≫
        (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) S.P)
          (D.fiberι.app (op ⦋0⦌) x)).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (D.coherentEdgeToFiber S.P g))
          (V D.total (D.fiberι.app (op ⦋0⦌) x)) ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge S.alpha)
          (V D.total (D.fiberι.app (op ⦋0⦌) x)) := by
  let N := FinitePointed.obj.{u} n
  let jP := D.fiberι.app (op ⦋0⦌) S.P
  let jx := D.fiberι.app (op ⦋0⦌) x
  let LPN := D.coherentVertex S.P N
  let LxN := D.coherentVertex x N
  have hcoh_symm (u : D.fiber _⦋0⦌) :
      SSet.yonedaEquiv.symm (D.coherentEdgeToFiber u g).edge =
        lift (SSet.const u) (nerveEdge g) ≫ D.coherent :=
    Equiv.symm_apply_apply SSet.yonedaEquiv _
  have hnat := hCyl g (D.coherentEdgeToFiber S.P g) (D.coherentEdgeToFiber x g)
    (hcoh_symm S.P) (hcoh_symm x)
  apply (cancel_epi ((Q).map lP)).1
  have hγ_lP : (Q).map lP ≫ (Q).map (inv lP ≫ liftLN ≫ alphaMap) =
      (Q).map liftLN ≫ (Q).map alphaMap := by
    rw [← Functor.map_comp, IsIso.hom_inv_id_assoc, Functor.map_comp]
  have hexch :
      homotopyHomPrecompose (homotopyEnrichmentEdge S.alpha) (V D.total LxN) ≫
          homotopyHomPostcompose (V D.total S.Y)
            (homotopyEnrichmentEdge (D.coherentEdgeToFiber x g)) =
        homotopyHomPostcompose (V D.total LPN)
            (homotopyEnrichmentEdge (D.coherentEdgeToFiber x g)) ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge S.alpha) (V D.total jx) :=
    (homotopyHomPostcompose_precompose_exchange S.alpha (D.coherentEdgeToFiber x g)).symm
  have hι := congrArg (Q).map (mappingSpaceOverPostcompose_ι (p := D.proj) (f := 𝟙 N) S.Y
    (D.coherentEdgeToFiber x g) (D.coherentEdgeToFiber_over x g) (Category.id_comp g))
  rw [Functor.map_comp, Functor.map_comp] at hι
  calc
    (Q).map lP ≫ (Q).map (inv lP ≫ liftLN ≫ alphaMap) ≫
        (Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 N) S.Y
          (D.coherentEdgeToFiber x g) (D.coherentEdgeToFiber_over x g) (Category.id_comp g)) ≫
        (Q).map (mappingSpaceOver D.proj S.Y jx g).ι ≫
        (rightMappingSpaceHomotopyIso S.Y jx).hom
      = (Q).map liftLN ≫ ((Q).map alphaMap ≫ (Q).map (mappingSpaceOver D.proj S.Y LxN (𝟙 N)).ι ≫
          (rightMappingSpaceHomotopyIso S.Y LxN).hom) ≫
          homotopyHomPostcompose (V D.total S.Y)
            (homotopyEnrichmentEdge (D.coherentEdgeToFiber x g)) := by
            rw [← Category.assoc ((Q).map lP), hγ_lP, Category.assoc, Category.assoc,
              ← Category.assoc ((Q).map (mappingSpaceOverPostcompose ..)), hι, Category.assoc,
              rightMappingSpaceHomotopyIso_postcompose]
            simp only [Category.assoc]; rfl
    _ = ((Q).map liftLN ≫ (Q).map (mappingSpaceOver D.proj LPN LxN (𝟙 N)).ι ≫
          (rightMappingSpaceHomotopyIso LPN LxN).hom ≫
          homotopyHomPostcompose (V D.total LPN)
            (homotopyEnrichmentEdge (D.coherentEdgeToFiber x g))) ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge S.alpha) (V D.total jx) := by
            dsimp only [LPN, LxN, N, jx] at hexch ⊢
            rw [halphaMap]; simp only [Category.assoc]; rw [hexch]
    _ = (Q).map lP ≫ (Q).map (mappingSpaceOver D.proj jP jx (𝟙 (FinitePointed.obj 1))).ι ≫
          (rightMappingSpaceHomotopyIso jP jx).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge (D.coherentEdgeToFiber S.P g))
            (V D.total jx) ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge S.alpha) (V D.total jx) := by
            rw [hnat, ← hlP_ι, Functor.map_comp]; simp only [Category.assoc]; rfl

end CommutativeAlgebraOperad

end HigherAlgebra.Operad.CommutativeAlgebraCoproducts
