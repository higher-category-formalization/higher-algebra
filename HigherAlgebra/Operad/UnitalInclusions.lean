module

public import HigherAlgebra.FinitePointed.Zero
public import HigherAlgebra.Operad.InfinityOperad
public import LeanFormalizations.Quasicategories.WeakContractibility
import HigherAlgebra.Operad.InitialObjects
import HigherAlgebra.Quasicategory.CocartesianPrecomposition
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter6.CartesianConeTransport
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import LeanFormalizations.Quasicategories.MappingSpacesKan

/-!
# Inclusions of elements in a unital ∞-operad

Let `p : X ⟶ N(Fin∗)` be an ∞-operad such that all objects over `⟨0⟩` are initial. An ordinary
element `i` of a finite pointed set `M` gives a morphism `FinitePointed.inclusion M i` from `⟨1⟩`
to `M`, and this is a section of `ρ M i`. We show that it lifts to a section `s` of every
coCartesian lift `e` of `ρ M i`, and that composition with `s` is an equivalence from the space of
maps `y ⟶ z` over the identity of `⟨1⟩` to the space of maps `y ⟶ x` over the inclusion
(`IsInfinityOperad.exists_inclusion_edge`).

By the Segal condition, the space of maps `y ⟶ x` over the inclusion is a product indexed by the
ordinary elements of `M`. The factors for the elements different from `i` are spaces of maps over
the zero morphism, which are contractible because the ∞-operad is unital.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory.CartesianConeTransport (hasSimplicialHomotopyInverse_of_trivialKanFibrations)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsInitial IsWeaklyContractible
  isIso_toKanHomotopyCategory_map_iff_of_kan toKanHomotopyCategory
  isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra

namespace FinitePointed

/-- The morphism from `⟨1⟩` that sends the ordinary element to `i`. -/
@[expose] def inclusion (M : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity)) :
    FinitePointed.obj 1 ⟶ M :=
  ⟨Option.map fun _ ↦ i, rfl⟩

/-- The inclusion of the element `i` is a section of the morphism `ρ M i`. -/
theorem inclusion_comp_ρ_self (M : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity)) :
    inclusion M i ≫ ρ M i = 𝟙 _ := by
  refine Pointed.Hom.ext (funext fun x ↦ Option.ext fun j ↦ ?_)
  rw [comp_ρ_toFun_eq_some_iff]
  change Option.map _ x = some i ↔ x = some j
  obtain rfl : j = ⟨(0 : Fin 1)⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
  cases x with
  | none => simp
  | some x =>
    obtain rfl : x = ⟨(0 : Fin 1)⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
    simp

/-- For different elements `i` and `k`, the composite of the inclusion of `i` with `ρ M k` is the
zero morphism. -/
theorem inclusion_comp_ρ_of_ne {M : FinitePointed.{u}} {i k : ULift.{u} (Fin M.arity)}
    (h : i ≠ k) : inclusion M i ≫ ρ M k =
      zero_isZero_obj.{u}.from_ _ ≫ zero_isZero_obj.{u}.to_ _ := by
  have h₀ (x : Option (ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity))) :
      (zero_isZero_obj.{u}.from_ _ ≫ zero_isZero_obj.{u}.to_ (FinitePointed.obj 1)).toFun x =
        none := by
    change (zero_isZero_obj.{u}.to_ (FinitePointed.obj 1)).toFun
      ((zero_isZero_obj.{u}.from_ (FinitePointed.obj 1)).toFun x) = none
    generalize (zero_isZero_obj.{u}.from_ (FinitePointed.obj 1)).toFun x = y
    cases y with
    | none => exact (zero_isZero_obj.{u}.to_ _).map_point
    | some y => exact Fin.elim0 y.down
  refine Pointed.Hom.ext (funext fun x ↦ Option.ext fun j ↦ ?_)
  rw [comp_ρ_toFun_eq_some_iff]
  refine iff_of_false (fun hx ↦ ?_) fun hx ↦ by cases (h₀ x).symm.trans hx
  cases x with
  | none => cases hx
  | some x => exact h (Option.some.inj hx)

end FinitePointed

namespace Operad

open FinitePointed (inclusion ρ zero_isZero_obj)

variable {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}

/-- In a unital ∞-operad the space of maps to an object over `⟨1⟩` over the zero morphism is weakly
contractible. -/
theorem IsInfinityOperad.isWeaklyContractible_mappingSpaceOver_zero (hp : IsInfinityOperad p)
    (h₀ : ∀ x : X _⦋0⦌, p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      IsInitial X x) {M : FinitePointed.{u}} {x y : X _⦋0⦌}
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
    IsWeaklyContractible (mappingSpaceOver p x y
      (zero_isZero_obj.{u}.from_ M ≫ zero_isZero_obj.{u}.to_ (FinitePointed.obj 1)) :
        SSet.{u}) := by
  obtain ⟨x', e, he⟩ := hp.1 M (FinitePointed.obj 0) (zero_isZero_obj.{u}.from_ M)
    (fun i ↦ Fin.elim0 i.down) x hx
  obtain ⟨φ, hφ⟩ := he.exists_hasSimplicialHomotopyInverse (zero_isZero_obj.{u}.to_ _) hy
  refine (isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map φ
    ((isIso_toKanHomotopyCategory_map_iff_of_kan φ).2 hφ)).1 ?_
  rw [zero_isZero_obj.{u}.eq_of_src (zero_isZero_obj.{u}.to_ _) (FinitePointed.allToOne _)]
  exact (isInitial_iff_isWeaklyContractible_nullary hp.1 hp.2.1 he.1.target).1
    (h₀ _ he.1.target) y hy

private theorem hasSimplicialHomotopyInverse_π {J : Type u} (A : J → SSet.{u}) (i : J)
    [∀ j, (A j).KanComplex] (h : ∀ j, j ≠ i → IsWeaklyContractible (A j)) :
    HasSimplicialHomotopyInverse (Pi.π A i) := by
  classical
  refine hasSimplicialHomotopyInverse_of_trivialKanFibrations
    fun K L j hj ↦ ⟨fun {a b} sq ↦ ?_⟩
  have hl (k) (hk : k ≠ i) : ∃ l : L ⟶ A k, j ≫ l = a ≫ Pi.π A k := by
    have sq' : CommSq (a ≫ Pi.π A k) j (terminal.from (A k)) (terminal.from L) :=
      ⟨terminal.hom_ext _ _⟩
    have := ((LeanFormalizations.Quasicategories.isWeaklyContractible_iff_rlp_monomorphisms _).1
      (h k hk) j
      (modelCategoryQuillen.I_le_monomorphisms _ hj)).sq_hasLift sq'
    exact ⟨sq'.lift, sq'.fac_left⟩
  have hl' (k) : ∃ l : L ⟶ A k, j ≫ l = a ≫ Pi.π A k ∧ ∀ h : k = i, l = b ≫ eqToHom (h ▸ rfl) := by
    by_cases hk : k = i
    · subst hk
      exact ⟨b, sq.w.symm, fun _ ↦ (Category.comp_id b).symm⟩
    · obtain ⟨l, hl⟩ := hl k hk
      exact ⟨l, hl, fun h ↦ absurd h hk⟩
  choose l hl hl' using hl'
  refine CommSq.HasLift.mk' ⟨Pi.lift l, Pi.hom_ext _ _ fun k ↦ ?_, ?_⟩
  · rw [Category.assoc, Pi.lift_comp_π, hl]
  · rw [Pi.lift_comp_π, hl' i rfl, eqToHom_refl, Category.comp_id]

private theorem hasSimplicialHomotopyInverse_postcompose_id (y : X _⦋0⦌) {z : X _⦋0⦌}
    {N : FinitePointed.{u}} {g k : N ⟶ N} (hg : g = 𝟙 N) {e : Edge z z} (he : e = Edge.id z)
    (h : EdgeOver p e g) (w : 𝟙 N ≫ g = k) :
    HasSimplicialHomotopyInverse (mappingSpaceOverPostcompose y e h w) := by
  subst hg he
  obtain rfl : k = 𝟙 N := w.symm.trans (Category.comp_id _)
  exact hasSimplicialHomotopyInverse_mappingSpaceOverPostcompose y (Edge.InvStruct.invStructId z)
    (𝟙 N) h

private theorem exists_inclusion_edge_aux (hp : IsInfinityOperad p)
    (h₀ : ∀ x : X _⦋0⦌, p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      IsInitial X x) {M : FinitePointed.{u}} {x : X _⦋0⦌} (i : ULift.{u} (Fin M.arity))
    (D : ULift.{u} (Fin M.arity) → Σ z : X _⦋0⦌, Edge x z)
    (hD : ∀ k, IsCocartesianLift p (D k).2 (ρ M k)) :
    ∃ (s : Edge (D i).1 x) (hs : EdgeOver p s (inclusion M i)), homMk s ≫ homMk (D i).2 = 𝟙 _ ∧
      ∀ y : X _⦋0⦌, p.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        HasSimplicialHomotopyInverse (mappingSpaceOverPostcompose y s hs
          (Category.id_comp (inclusion M i))) := by
  have hz (k) : p.app (op ⦋0⦌) (D k).1 = ComposableArrows.mk₀ (FinitePointed.obj 1) :=
    (hD k).1.target
  have hx := (hD i).1.source
  have hn (k) (hk : k ≠ i) {y : X _⦋0⦌}
      (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
      IsWeaklyContractible (mappingSpaceOver p y (D k).1 (inclusion M i ≫ ρ M k) : SSet.{u}) := by
    rw [FinitePointed.inclusion_comp_ρ_of_ne hk.symm]
    exact hp.isWeaklyContractible_mappingSpaceOver_zero h₀ hy (hz k)
  have product {y : X _⦋0⦌} (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
      IsMappingSpaceProduct p (ρ M) (inclusion M i) y x (fun k ↦ (D k).1) fun k ↦ (D k).2 :=
    hp.2.1 _ _ _ y x hy hx _ _ hD
  obtain ⟨d, hd, hd'⟩ : ∃ d : ∀ k, Edge (D i).1 (D k).1,
      (∀ k, EdgeOver p (d k) (inclusion M i ≫ ρ M k)) ∧ d i = Edge.id _ := by
    have h (k) : ∃ d : Edge (D i).1 (D k).1, EdgeOver p d (inclusion M i ≫ ρ M k) ∧
        ∀ h : k = i, d = h ▸ Edge.id _ := by
      by_cases hk : k = i
      · subst hk
        refine ⟨Edge.id _, ?_, fun _ ↦ rfl⟩
        rw [FinitePointed.inclusion_comp_ρ_self]
        exact EdgeOver.id (hz k)
      · obtain ⟨a⟩ := HigherToposTheory.IsWeaklyContractible.nonempty
          ((HigherToposTheory.isWeaklyContractible_iff_shared _).2 (hn k hk (hz i)))
        exact ⟨_, mem_mappingSpaceOver_zero.1 a.2, fun h ↦ absurd h hk⟩
    choose d hd hd' using h
    exact ⟨d, hd, hd' i rfl⟩
  obtain ⟨s, hs, hs'⟩ := (product (hz i)).exists_edge d hd
  refine ⟨s, hs, ?_, fun y hy ↦ ?_⟩
  · rw [nonempty_compStruct_iff.1 (hs' i), hd', HomotopyCategory.homMk_id]
  · have kan (k) : (mappingSpaceOver p y (D k).1 (inclusion M i ≫ ρ M k) : SSet.{u}).KanComplex :=
      inferInstance
    have : (∏ᶜ fun k ↦ (mappingSpaceOver p y (D k).1
        (inclusion M i ≫ ρ M k) : SSet.{u})).KanComplex :=
      LeanFormalizations.Quasicategories.kanComplex_pi _ kan
    have h₁ := (isMappingSpaceProduct_iff fun k ↦ (hD k).1).1 (product hy)
    have h₂ := hasSimplicialHomotopyInverse_π _ i fun k hk ↦ hn k hk hy
    obtain ⟨H⟩ := nonempty_homotopy_mappingSpaceOverPostcompose_comp (p := p) y (hs' i).some hs
      (hD i).1 (hd i) (Category.id_comp _) rfl (Category.id_comp _)
    have h₃ := hasSimplicialHomotopyInverse_postcompose_id (p := p) y
      (FinitePointed.inclusion_comp_ρ_self M i) hd' (hd i) (Category.id_comp _)
    rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at h₁ h₂ h₃ ⊢
    have h₄ := IsIso.comp_isIso' h₁ h₂
    rw [← Functor.map_comp, Limits.Pi.lift_comp_π] at h₄
    have h₅ := (HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨H⟩
    rw [Functor.map_comp] at h₅
    exact IsIso.of_isIso_fac_right h₅

/-- Let `e` be a coCartesian lift of `ρ M i` with source `x` in a unital ∞-operad. Then `e` has a
section `s` over the inclusion of `i`, and composition with `s` is an equivalence from the space of
maps to the target of `e` over the identity to the space of maps to `x` over the inclusion. -/
theorem IsInfinityOperad.exists_inclusion_edge (hp : IsInfinityOperad p)
    (h₀ : ∀ x : X _⦋0⦌, p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      IsInitial X x) {M : FinitePointed.{u}} {x z : X _⦋0⦌} {i : ULift.{u} (Fin M.arity)}
    {e : Edge x z} (he : IsCocartesianLift p e (ρ M i)) :
    ∃ (s : Edge z x) (hs : EdgeOver p s (inclusion M i)), homMk s ≫ homMk e = 𝟙 _ ∧
      ∀ y : X _⦋0⦌, p.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        HasSimplicialHomotopyInverse (mappingSpaceOverPostcompose y s hs
          (Category.id_comp (inclusion M i))) := by
  classical
  choose w d hd using fun k ↦ hp.1 M _ (ρ M k) (FinitePointed.isInert_ρ M k) x he.1.source
  have h := exists_inclusion_edge_aux hp h₀ i
    (Function.update (fun k ↦ ⟨w k, d k⟩) i ⟨z, e⟩) fun k ↦ by
      by_cases hk : k = i
      · subst hk
        rw [Function.update_self]
        exact he
      · rw [Function.update_of_ne hk]
        exact hd k
  rwa [Function.update_self] at h

end Operad

end HigherAlgebra
