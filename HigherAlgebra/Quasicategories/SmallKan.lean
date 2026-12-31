module

public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
import HigherToposTheory.Chapter6.KanArrowRelativeMinimal
import HigherToposTheory.Chapter5.SimplicialHomotopyAction
import LeanFormalizations.Quasicategories.StandardSimplexCylinderCollapse
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations

/-!
# Small models of Kan complexes

In a minimal Kan complex, the fillers of a fixed boundary inject into a homotopy
group. Together with the bound on components this bounds all degrees by induction.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v
namespace HigherAlgebra.Quasicategories

variable {K : SSet.{u}} [K.KanComplex]

/-- Extend a boundary cylinder with a prescribed terminal face by lifting
against the pushout product of the inclusion and the terminal endpoint. -/
private theorem extendAtOne {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (H : A ⊗ Δ[1] ⟶ K) (f : B ⟶ K) (hf : ι₁ ≫ H = i ≫ f) :
    ∃ G : B ⊗ Δ[1] ⟶ K, ι₁ ≫ G = f ∧ (i ▷ Δ[1]) ≫ G = H := by
  let d : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
  have hd : SSet.anodyneExtensions d :=
    rightAnodyneExtensions_le_anodyneExtensions _ rightAnodyneExtensions_terminalEndpoint
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i d
  have ep (T : SSet.{u}) : T ◁ d = fst _ _ ≫ ι₁ := by
    dsimp [d]
    rw [stdSimplex.δ_zero_eq_const]
    ext <;> rfl
  have hw : (i ▷ Δ[0]) ≫ fst _ _ ≫ f = (A ◁ d) ≫ H := by
    rw [ep, Category.assoc, hf, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  let a := P.isPushout.desc (fst _ _ ≫ f) H hw
  have sq : CommSq a P.ι (terminal.from K) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((anodyneExtensions_pushoutObjObjι P hd (terminal.from K)
    (mem_fibrations _)).sq_hasLift sq).exists_lift
  refine ⟨l.l, ?_, ?_⟩
  · have he : P.inl ≫ P.ι = B ◁ d := P.inl_ι
    rw [ep] at he
    have h := P.isPushout.inl_desc (fst _ _ ≫ f) H hw
    change P.inl ≫ a = _ at h
    rw [← l.fac_left, ← Category.assoc, he, Category.assoc] at h
    let s := CartesianMonoidalCategory.lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B)
    simpa only [s, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp] using
      congrArg (s ≫ ·) h
  · have he : P.inr ≫ P.ι = i ▷ Δ[1] := P.inr_ι
    rw [← he, Category.assoc, l.fac_left]
    exact P.isPushout.inr_desc _ _ _

private theorem invertible (e : K _⦋1⦌) : Nonempty (Edge.mk' e).InvStruct :=
  edge_mem_equivalenceCore_iff.mp
    (range_le_equivalenceCore_of_kanComplex (𝟙 K) _ ⟨e, rfl⟩)

private theorem smallVertices (hK : IsMinimalQuasicategory K) (h : Small.{v} (π₀ K)) :
    Small.{v} (K _⦋0⦌) := by
  apply small_of_injective (f := π₀.mk)
  intro x y he
  rw [π₀.mk_eq_mk_iff] at he
  induction he with
  | rel a b hab =>
    obtain ⟨e⟩ := hab
    have hi : e.InvStruct := (invertible e.edge).some.ofEq rfl
    have heq := hK.2 0 _ _ (isHomotopicRelOver_const_of_invStruct hi)
    apply SSet.yonedaEquiv.symm.injective
    rwa [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem pointed_eq (hK : IsMinimalKanFibration (terminal.from K))
    {n : ℕ} {x : K _⦋0⦌} {p q : K.PtSimplex (n + 1) x}
    (h : SimplicialHomotopyGroup.mk p = SimplicialHomotopyGroup.mk q) :
    p.map = q.map := by
  obtain ⟨H⟩ := nonempty_relativeHomotopy_of_mk_eq h
  exact hK.2 _ _ _ ⟨H.h, H.h₀, H.h₁, terminal.hom_ext _ _,
    by rw [H.rel, p.comm]⟩

/-- Contract the boundary along one filler. Each other filler then gives a
pointed simplex by extending this same cylinder backwards. Minimality makes
the resulting homotopy class determine the original filler. -/
private theorem smallFillers (hK : IsMinimalKanFibration (terminal.from K))
    (n : ℕ) (hs : ∀ x : K _⦋0⦌, Small.{v} (SimplicialHomotopyGroup K (n + 1) x))
    (b : (∂Δ[n + 1] : SSet.{u}) ⟶ K) :
    Small.{v} {f : Δ[n + 1] ⟶ K // (boundary (n + 1)).ι ≫ f = b} := by
  let F := {f : Δ[n + 1] ⟶ K // (boundary (n + 1)).ι ≫ f = b}
  rcases isEmpty_or_nonempty F with he | hn
  · exact small_of_injective (f := fun _ : F ↦ ()) (fun x ↦ isEmptyElim x)
  obtain ⟨σ⟩ := hn
  let x := σ.val.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let i := (boundary.{u} (n + 1)).ι
  let H := (i ▷ Δ[1]) ≫ standardSimplexCylinderCollapse (n + 1) ≫ σ.val
  have h₀ : ι₀ ≫ H = SSet.const x := by
    dsimp only [H]
    rw [← Category.assoc, ι₀_comp, Category.assoc, ← Category.assoc ι₀,
      (standardSimplexCylinderCollapse_endpoints _).1, const_comp, comp_const]
  have h₁ : ι₁ ≫ H = b := by
    dsimp only [H]
    rw [← Category.assoc, ι₁_comp, Category.assoc, ← Category.assoc ι₁,
      (standardSimplexCylinderCollapse_endpoints _).2, Category.id_comp]
    exact σ.property
  choose G he hb using fun f : F ↦ extendAtOne i H f.val (h₁.trans f.property.symm)
  let p (f : F) : K.PtSimplex (n + 1) x :=
    { map := ι₀ ≫ G f
      comm := by
        rw [← Category.assoc, ← ι₀_comp, Category.assoc, hb, h₀]
        rfl }
  have hm : IsMinimalQuasicategory K :=
    (isMinimalInnerFibration_iff_isMinimalKanFibration _).2 hK
  let := hs x
  refine small_of_injective (f := fun f : F ↦ SimplicialHomotopyGroup.mk (p f)) ?_
  intro f g h
  apply Subtype.ext
  rw [← he, ← he]
  exact hm.eq_of_common_source _ _ _ (pointed_eq hK h) ((hb f).trans (hb g).symm)
    (fun _ ↦ invertible _) (fun _ ↦ invertible _)

private theorem smallMinimal (hK : IsMinimalKanFibration (terminal.from K))
    (h₀ : Small.{v} (π₀ K))
    (hs : ∀ (n : ℕ) (x : K _⦋0⦌), Small.{v} (SimplicialHomotopyGroup K (n + 1) x)) :
    FunctorToTypes.Small.{v} K := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with | _ n => ?_
  induction n with
  | zero =>
    exact smallVertices ((isMinimalInnerFibration_iff_isMinimalKanFibration _).2 hK) h₀
  | succ n ih =>
    have : Small.{v} ((Δ[n] : SSet.{u}) ⟶ K) :=
      small_of_injective SSet.yonedaEquiv.injective
    have : Small.{v} ((∂Δ[n + 1] : SSet.{u}) ⟶ K) := by
      refine small_of_injective (f := fun b : (∂Δ[n + 1] : SSet.{u}) ⟶ K ↦
        fun i : Fin (n + 2) ↦ boundary.ι i ≫ b) ?_
      intro f g h
      apply boundary.hom_ext
      exact fun i ↦ congrFun h i
    let r := fun f : (Δ[n + 1] : SSet.{u}) ⟶ K ↦ (boundary (n + 1)).ι ≫ f
    let (b : (∂Δ[n + 1] : SSet.{u}) ⟶ K) := smallFillers hK n (hs n) b
    exact small_of_surjective ((Equiv.sigmaFiberEquiv r).trans SSet.yonedaEquiv).surjective

/-- A Kan complex is essentially small if its set of components and all its
positive homotopy groups are small in the chosen universe. -/
public theorem isEssentiallySmallSpace_of_small_homotopyGroups
    (h₀ : Small.{v} (π₀ K))
    (hs : ∀ (n : ℕ) (x : K _⦋0⦌), Small.{v} (SimplicialHomotopyGroup K (n + 1) x)) :
    IsEssentiallySmallSpace.{v} K := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory
  obtain ⟨M, i, r, _, hr, _, hm, hi, _⟩ := exists_minimalKanModel (terminal.from K)
  rw [terminal.hom_ext (i ≫ terminal.from K) (terminal.from M)] at hm
  let : M.KanComplex := hm.1
  refine ⟨M, smallMinimal hm ?_ ?_, inferInstance, i, (weakEquivalence_iff i).1 hi⟩
  · apply small_of_injective (f := mapπ₀ i)
    exact Function.LeftInverse.injective (g := mapπ₀ r) fun a ↦ by
      rw [← mapπ₀_comp_apply, hr, mapπ₀_id_apply]
  · intro n x
    let := hs n (i.app _ x)
    apply small_of_injective (f := SimplicialHomotopyGroup.map (n := n + 1) (x := x) i _ rfl)
    apply Function.LeftInverse.injective (g := SimplicialHomotopyGroup.map r x
      (by change (i ≫ r).app _ x = x; rw [hr]; rfl))
    intro a
    rw [← SimplicialHomotopyGroup.map_comp]
    have key (f : M ⟶ M) (hf : f = 𝟙 M) (e : f.app (op ⦋0⦌) x = x) :
        SimplicialHomotopyGroup.map f x e a = a := by
      subst f
      exact SimplicialHomotopyGroup.map_id a
    exact key _ hr _

end HigherAlgebra.Quasicategories
