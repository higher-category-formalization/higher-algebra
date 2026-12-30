module

public import HigherAlgebra.Quasicategory.MappingSpaceProduct
import HigherToposTheory.Chapter1.LocalizedKanMaps
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions

/-!
# Iterated decompositions of mapping spaces

Let `p : X ⟶ N(C)` be a map from a quasicategory to the nerve of an ordinary category. The predicate
`IsMappingSpaceProduct` can be checked after a change of the index set along a bijection.

Suppose that `y` has edges `e i : y ⟶ z i` and that each `z i` has edges `d i j : z i ⟶ w i j`. If
the mapping spaces to `y` decompose along the composites `y ⟶ w i j`, and the mapping spaces to each
`z i` decompose along the edges `d i j`, then the mapping spaces to `y` decompose along the edges
`e i`.
-/

public section

open CategoryTheory HigherAlgebra.SimplicialSet Limits Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  isIso_toKanHomotopyCategory_map_iff_of_kan kanComplex_pi toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C] {X : SSet.{u}} {p : X ⟶ nerve C} [X.Quasicategory]
  {M N : C} {x y : X _⦋0⦌} {J J' : Type u} {R : J → C} {r : ∀ j, N ⟶ R j} {f : M ⟶ N}
  {z : J → X _⦋0⦌} {e : ∀ j, Edge y (z j)}

/-- The predicate `IsMappingSpaceProduct` can be checked after a change of the index set along a
bijection. -/
theorem IsMappingSpaceProduct.of_equiv (ε : J' ≃ J)
    (h : IsMappingSpaceProduct p (fun j ↦ r (ε j)) f x y (fun j ↦ z (ε j)) (fun j ↦ e (ε j))) :
    IsMappingSpaceProduct p r f x y z e := by
  obtain ⟨φ, hφ, hφ'⟩ := h
  let A (j : J) : SSet.{u} := (mappingSpaceOver p x (z j) (f ≫ r j) : SSet.{u})
  have hA (j) : (A j).KanComplex := kanComplex_mappingSpaceOver x (z j) (f ≫ r j)
  have : (∏ᶜ A).KanComplex := kanComplex_pi _ fun _ ↦ inferInstance
  have : (∏ᶜ fun j ↦ A (ε j)).KanComplex := kanComplex_pi _ fun _ ↦ inferInstance
  refine ⟨φ ≫ (Pi.reindex ε A).hom, fun j ↦ ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := ε.surjective j
    rw [← hφ j, Category.assoc]
    exact congrArg (φ ≫ ·) (Pi.reindex_hom_π_assoc ε A j _)
  · rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at hφ' ⊢
    rw [Functor.map_comp]
    infer_instance

private theorem IsMappingSpaceProduct.hasSimplicialHomotopyInverse_lift
    (h : IsMappingSpaceProduct p r f x y z e) (he : ∀ j, EdgeOver p (e j) (r j))
    {g : ∀ j, M ⟶ R j} (hg : ∀ j, f ≫ r j = g j) :
    HasSimplicialHomotopyInverse
      (Pi.lift fun j ↦ mappingSpaceOverPostcompose (p := p) x (e j) (he j) (hg j)) := by
  obtain rfl : (fun j ↦ f ≫ r j) = g := funext hg
  exact (isMappingSpaceProduct_iff he).1 h

/-- Suppose that the mapping spaces to `y` decompose along edges `c i j : y ⟶ w i j` that are
composites of `e i : y ⟶ z i` and `d i j : z i ⟶ w i j`. If the mapping spaces to each `z i`
decompose along the edges `d i j`, then the mapping spaces to `y` decompose along the `e i`. -/
theorem IsMappingSpaceProduct.of_sigma {L : J → Type u} {T : ∀ j, L j → C}
    {t : ∀ j l, R j ⟶ T j l} {w : ∀ j, L j → X _⦋0⦌} {d : ∀ j l, Edge (z j) (w j l)}
    {c : ∀ j l, Edge y (w j l)}
    (h : IsMappingSpaceProduct p (fun s : Σ j, L j ↦ r s.1 ≫ t s.1 s.2) f x y
      (fun s ↦ w s.1 s.2) (fun s ↦ c s.1 s.2))
    (h' : ∀ j, IsMappingSpaceProduct p (t j) (f ≫ r j) x (z j) (w j) (d j))
    (he : ∀ j, EdgeOver p (e j) (r j)) (hd : ∀ j l, EdgeOver p (d j l) (t j l))
    (τ : ∀ j l, Edge.CompStruct (e j) (d j l) (c j l)) : IsMappingSpaceProduct p r f x y z e := by
  have hc (j l) : EdgeOver p (c j l) (r j ≫ t j l) := (he j).comp (τ j l) (hd j l)
  rw [isMappingSpaceProduct_iff fun s : Σ j, L j ↦ hc s.1 s.2] at h
  rw [isMappingSpaceProduct_iff he]
  let A (j : J) : SSet.{u} := (mappingSpaceOver p x (z j) (f ≫ r j) : SSet.{u})
  let B (j : J) (l : L j) : SSet.{u} := (mappingSpaceOver p x (w j l) (f ≫ r j ≫ t j l) : SSet.{u})
  have hA (j) : (A j).KanComplex := kanComplex_mappingSpaceOver x (z j) (f ≫ r j)
  have hB (j l) : (B j l).KanComplex := kanComplex_mappingSpaceOver x (w j l) (f ≫ r j ≫ t j l)
  have : (∏ᶜ A).KanComplex := kanComplex_pi _ fun _ ↦ inferInstance
  have hB' (j) : (∏ᶜ B j).KanComplex := kanComplex_pi _ fun _ ↦ inferInstance
  have : (∏ᶜ fun j ↦ ∏ᶜ B j).KanComplex := kanComplex_pi _ fun _ ↦ inferInstance
  have : (∏ᶜ fun s : Σ j, L j ↦ B s.1 s.2).KanComplex := kanComplex_pi _ fun _ ↦ inferInstance
  let F : (mappingSpaceOver p x y f : SSet.{u}) ⟶ ∏ᶜ A :=
    Pi.lift fun j ↦ mappingSpaceOverPostcompose x (e j) (he j) rfl
  let Ψ (j : J) : A j ⟶ ∏ᶜ B j :=
    Pi.lift fun l ↦ mappingSpaceOverPostcompose x (d j l) (hd j l) (Category.assoc _ _ _)
  have hΨ : HasSimplicialHomotopyInverse (Limits.Pi.map Ψ) :=
    LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_piMap _ fun j ↦
      (h' j).hasSimplicialHomotopyInverse_lift (hd j) _
  let G : ∏ᶜ A ⟶ ∏ᶜ fun s : Σ j, L j ↦ B s.1 s.2 := Limits.Pi.map Ψ ≫ (piPiIso _ B).hom
  have hG : IsIso (toKanHomotopyCategory.map G) := by
    rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at hΨ
    rw [Functor.map_comp]
    infer_instance
  have H : Nonempty (SSet.Homotopy (F ≫ G) (Pi.lift fun s : Σ j, L j ↦
      mappingSpaceOverPostcompose (p := p) (f := f) x (c s.1 s.2) (hc s.1 s.2) rfl)) := by
    refine nonempty_homotopy_pi fun s ↦ ?_
    have h₁ : (F ≫ G) ≫ Pi.π _ s = mappingSpaceOverPostcompose x (e s.1) (he s.1) rfl ≫
        mappingSpaceOverPostcompose x (d s.1 s.2) (hd s.1 s.2) (Category.assoc _ _ _) := by
      simp [F, G, Ψ, piPiIso]
    rw [h₁, Limits.Pi.lift_comp_π]
    exact nonempty_homotopy_mappingSpaceOverPostcompose_comp x (τ s.1 s.2) _ _ _ _ _ _
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at h ⊢
  rw [← (HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 H,
    Functor.map_comp] at h
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map G)

end HigherAlgebra.Quasicategory
