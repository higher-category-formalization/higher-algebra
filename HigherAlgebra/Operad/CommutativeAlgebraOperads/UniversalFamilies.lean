module

public import HigherAlgebra.Operad.AlgebraOperadFibration
public import HigherAlgebra.Operad.CommutativeAlgebraOperads.SmashAction
public import HigherAlgebra.Operad.CoproductDiagrams
public import HigherAlgebra.Operad.OperadMap
public import HigherAlgebra.Quasicategory.NerveFiber
import HigherAlgebra.Operad.BifunctorEdges
import HigherAlgebra.Operad.CocartesianOperadAlgebras
import HigherAlgebra.Operad.CommutativeAlgebraCoproducts.AlgebraOperad
import HigherAlgebra.Operad.CommutativeAlgebraOperads.DiagramAction
import HigherAlgebra.Operad.CommutativeAlgebraOperads.Recognition
import HigherAlgebra.Operad.CoproductDiagramOperad
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Quasicategories.ExtensionAlongEquivalence
import HigherAlgebra.Quasicategory.FunctorSubcategories
import HigherAlgebra.Stable.LeftCompletionMap
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
-- The private theorem `vertex_left_eq` of this module is used.
import all HigherAlgebra.Operad.AlgebraFiberRestriction
-- The private theorem `baseMap_assoc` of this module is used.
import all HigherAlgebra.Operad.PreoperadMonoidal

/-!
# The ∞-operad of commutative algebras is coCartesian

Let `p : C ⟶ N(Fin∗)` be an ∞-operad. The ∞-operad of commutative algebras in `C` is the base `A` of
the universal family `E : A × N(Fin∗) ⟶ C` of algebras over `N(Fin∗)` with respect to the smash
product of finite pointed sets. The smash product acts on `A`: an algebra `a` and a finite pointed
set `K` give the algebra `a(K ∧ -)` (`IsUniversalAlgebraFamily.exists_isSmashAction`).

An ∞-operad with an action of the smash product is equivalent to the ∞-operad of coproduct diagrams
with values in its fiber over `⟨1⟩` (`IsSmashAction.exists_isCategoricalEquivalence_family`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.FinitePointed
  HigherAlgebra.Quasicategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Operad.CoproductDiagrams
open HigherAlgebra.Operad.CommutativeAlgebraCoproducts (isOperadBifunctor_baseMap_smash)
open HigherAlgebra.Operad.SmashPattern (baseMap)
open HigherAlgebra.Stable (functionSpaceVertexEquiv_symm_ihom_map)
open HigherToposTheory (areHomotopic_iff_nonempty_iso nerveVertex overMappingSpace
  overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence
  isCategoricalEquivalence_iff_categoricalEquivalences)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open CommutativeAlgebraOperads

variable {A C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}} {π : A ⟶ FinitePointed.nerve.{u}}
  {E : A ⊗ FinitePointed.nerve.{u} ⟶ C}

/-- The smash product acts on the base of the universal family of commutative algebras. -/
theorem IsUniversalAlgebraFamily.exists_isSmashAction [C.Quasicategory]
    (hE : IsUniversalAlgebraFamily (𝟙 _) p (baseMap smashFunctor.{u}) p π E)
    (hp : IsInfinityOperad p) : ∃ T, IsSmashAction π T := by
  let P := FinitePointed.nerve.{u}
  let f := baseMap smashFunctor.{u}
  have hf : IsOperadBifunctor f (𝟙 P) (𝟙 P) (𝟙 P) f := isOperadBifunctor_baseMap_smash
  have hE' : IsOperadBifunctor f π (𝟙 P) p E := by
    simpa only [Category.comp_id] using hE.isOperadBifunctor isInfinityOperad_id
      isInfinityOperad_id hp hf hp.isOperadFibration
  have hinert (α : Δ[1] ⟶ A) : IsInertEdge π α ↔ IsInertEdge (𝟙 P) (α ≫ π) ∧
      ∀ β : Δ[1] ⟶ P, IsInertEdge (𝟙 P) β → IsInertEdge p (lift α β ≫ E) := by
    simpa only [Category.comp_id] using hE.isInertEdge_iff_forall_isInertEdge isInfinityOperad_id
      isInfinityOperad_id hp hf hp.isOperadFibration α
  -- The family of the algebras `a(K ∧ -)`.
  let F : (A ⊗ P) ⊗ P ⟶ C := (α_ A P P).hom ≫ A ◁ f ≫ E
  have hF {K : SSet.{u}} (a : K ⟶ A) (k l : K ⟶ P) :
      lift (lift a k) l ≫ F = lift a (lift k l ≫ f) ≫ E := by
    simp only [F, lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc]
  obtain ⟨T, ⟨hT, hT'⟩, -⟩ := hE.existsUnique (π ▷ P ≫ f) F (by
    rw [Category.assoc, Category.assoc, hE.comp_eq, whisker_exchange_assoc,
      ← associator_naturality_left_assoc, comp_whiskerRight, Category.assoc]
    exact congrArg (_ ≫ ·) baseMap_assoc.symm) fun v β hβ ↦ by
    have hv : (SSet.const v : Δ[1] ⟶ A ⊗ P) = lift (SSet.const ((fst A P).app (op ⦋0⦌) v))
        (SSet.const ((snd A P).app (op ⦋0⦌) v)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
    rw [hv, hF]
    exact hE.isInertEdge _ _ (hf.2 _ _ (isInertEdge_const (𝟙 P) _) hβ)
  have hT'' {K : SSet.{u}} (a : K ⟶ A) (k l : K ⟶ P) :
      lift (lift a k ≫ T) l ≫ E = lift a (lift k l ≫ f) ≫ E := by
    rw [← hF, ← hT', lift_whiskerRight_assoc]
  refine ⟨T, ⟨hT.trans (by rw [tensorHom_id]), fun α β hα hβ ↦ (hinert _).2 ⟨?_, fun γ hγ ↦ ?_⟩⟩,
    hE.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hT, lift_whiskerRight_assoc]
    exact hf.2 _ _ ((hinert α).1 hα).1 hβ
  · rw [hT'']
    exact hE'.2 _ _ hα (hf.2 _ _ hβ hγ)
  · rw [Category.assoc, hT, lift_whiskerRight_assoc, Category.id_comp,
      lift_const_one_baseMap]
  · have h {X : A ⟶ A} : X ▷ P = lift (fst A P ≫ X) (snd A P) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h, h, comp_lift_assoc, Category.comp_id, SSet.comp_const, hT'', lift_one_const_baseMap]

/-- The value of the restriction to the fibers over `M` at a map `a` of ∞-operads is the map between
the fibers given by `a`. -/
private theorem restriction_comp {X Y : SSet.{u}} {r : X ⟶ FinitePointed.nerve.{u}}
    {q : Y ⟶ FinitePointed.nerve.{u}} {M : FinitePointed.{u}}
    {R : overMappingSpace (Over.mk r) (Over.mk q) ⟶ (ihom (nerveFiber r M)).obj (nerveFiber q M)}
    (hR : R ≫ (ihom (nerveFiber r M)).map (nerveFiberι q M) =
      pullback.fst ((ihom (Over.mk r).left).map (Over.mk q).hom)
        (functionSpaceDiagramPoint (Over.mk r).hom) ≫ (pre (nerveFiberι r M)).app Y)
    (a : (overMappingSpace (Over.mk r) (Over.mk q)) _⦋0⦌) :
    (functionSpaceVertexEquiv _ _).symm (R.app (op ⦋0⦌) a) ≫ nerveFiberι q M =
      nerveFiberι r M ≫ (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk q) a).left := by
  have h := ConcreteCategory.congr_hom (congr_app hR (op ⦋0⦌)) a
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at h
  rw [vertex_left_eq, ← functionSpaceVertexEquiv_symm_ihom_map, h]
  exact functionSpaceVertexEquiv_symm_pre _ _

/-- An ∞-operad with an action of the smash product is equivalent to the ∞-operad of coproduct
diagrams with values in its fiber over `⟨1⟩`. -/
theorem CommutativeAlgebraOperads.IsSmashAction.exists_isCategoricalEquivalence_family
    [A.Quasicategory] {T : A ⊗ FinitePointed.nerve.{u} ⟶ A} (h : IsSmashAction π T)
    (hπ : IsInfinityOperad π) :
    ∃ F : A ⟶ (family (nerveFiber π (.obj 1))).left,
      IsOperadMap π (family (nerveFiber π (.obj 1))).hom F ∧ IsCategoricalEquivalence F := by
  let D := nerveFiber π (.obj 1)
  let q := (family D).hom
  obtain ⟨T', h'⟩ := exists_isSmashAction_family D
  obtain ⟨R₀, hR₀⟩ := exists_restriction_nerveFiber π q (.obj 1)
  let R := (algebraSubcomplex π q).ι ≫ R₀
  have hR : IsCategoricalEquivalence R := isCategoricalEquivalence_restriction_family hπ
    (fun _ hx ↦ h.isInitial hπ hx) (by rw [Category.assoc, hR₀])
  -- Choose an algebra whose restriction to the fibers is equivalent to the inverse of the
  -- isomorphism `fiberProjection D ⟨1⟩`.
  let G : D ⟶ nerveFiber q (.obj 1) := inv (fiberProjection D (.obj 1) ⟨0⟩)
  have := hR.isEquivalence_mapHomotopyCategory
  obtain ⟨a, ⟨i⟩⟩ : ∃ a : (algebraSubcomplex π q : SSet.{u}) _⦋0⦌,
      Nonempty (HomotopyCategory.mk (R.app (op ⦋0⦌) a) ≅
        HomotopyCategory.mk (functionSpaceVertexEquiv _ _ G)) := by
    obtain ⟨a, ha⟩ := HomotopyCategory.objEquiv.symm.surjective ((mapHomotopyCategory R).objPreimage
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ G)))
    exact ⟨a, ⟨(mapHomotopyCategory R).mapIso (eqToIso ha) ≪≫
      (mapHomotopyCategory R).objObjPreimageIso _⟩⟩
  let F₁ : D ⟶ nerveFiber q (.obj 1) := (functionSpaceVertexEquiv _ _).symm (R.app (op ⦋0⦌) a)
  have hF₁ : IsCategoricalEquivalence F₁ :=
    (isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalences_of_areHomotopic_comp (f := 𝟙 D) (g := G)
        (MorphismProperty.id_mem _ _) (categoricalEquivalences.of_isIso _)
        ((areHomotopic_iff_nonempty_iso _ _).2 (by
          rw [Category.id_comp, Equiv.apply_symm_apply]
          exact ⟨i⟩)))
  refine ⟨_, mem_algebraSubcomplex_zero.1 a.2, h.isCategoricalEquivalence h' hπ
    isInfinityOperad_family (mem_algebraSubcomplex_zero.1 a.2) (F₁ := F₁) ?_ hF₁⟩
  exact restriction_comp hR₀ a.1

end HigherAlgebra.Operad
