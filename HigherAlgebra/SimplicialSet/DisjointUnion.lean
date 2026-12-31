module

public import HigherAlgebra.SimplicialSet.FullSubcomplexHomotopy
import LeanFormalizations.Quasicategories.KanReplacement

/-!
# Simplicial sets that are disjoint unions of full subcomplexes

Let `Q i` be predicates on the vertices of a simplicial set `Z`. Suppose that they are invariant
along edges and that every vertex satisfies exactly one of them. Then `Z` is the disjoint union of
the full subcomplexes on the `Q i`. Maps out of `Z` are given by maps out of these parts
(`existsUnique_ι_comp_eq`), and homotopies can be constructed on each part. It follows that a map is
a homotopy equivalence if it restricts to homotopy equivalences of the parts
(`hasSimplicialHomotopyInverse_of_parts`).

The pinned libraries write a simplicial set as the coproduct of its connected components. Here the
parts can be larger unions of components and are indexed by an arbitrary type, and the statement on
homotopy equivalences is new.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open HigherToposTheory (fullSubcategory mem_fullSubcategory_obj)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse simplicialHomotopyOfCylinder)
open LeanFormalizations.Quasicategories.KanHomotopyCategory (homotopy_postcomp)
open scoped Simplicial

universe v u

namespace HigherAlgebra.SimplicialSet

variable {I : Type v} {Y Z W : SSet.{u}} {Q : I → ObjectProperty Z.HomotopyCategory}

private theorem mem_of_vertex {R : ObjectProperty Z.HomotopyCategory}
    (hR : ∀ ⦃s t : Z _⦋0⦌⦄, Edge s t → (R (.mk s) ↔ R (.mk t))) {n : SimplexCategory}
    {s : Z.obj (op n)} (v : ⦋0⦌ ⟶ n) (h : R (.mk (Z.map v.op s))) :
    s ∈ (fullSubcategory Z R).obj (op n) := by
  rw [fullSubcategory_eq_componentSubcomplex hR]
  exact (LeanFormalizations.Quasicategories.mem_componentSubcomplex_iff _ s v).2 h

/-- If the predicates `Q i` are invariant along edges and every vertex satisfies exactly one of
them, then a family of maps out of the full subcomplexes on the `Q i` comes from exactly one map out
of the whole simplicial set. -/
theorem existsUnique_ι_comp_eq
    (hQ : ∀ i ⦃s t : Z _⦋0⦌⦄, Edge s t → (Q i (.mk s) ↔ Q i (.mk t)))
    (hu : ∀ s : Z _⦋0⦌, ∃! i, Q i (.mk s)) (g : ∀ i, (fullSubcategory Z (Q i) : SSet.{u}) ⟶ W) :
    ∃! G : Z ⟶ W, ∀ i, (fullSubcategory Z (Q i)).ι ≫ G = g i := by
  choose idx h₁ h₂ using hu
  -- The index of a simplex is the index of its first vertex.
  let v (n : SimplexCategory) : ⦋0⦌ ⟶ n := SimplexCategory.const _ _ 0
  have mem {n : SimplexCategoryᵒᵖ} (s : Z.obj n) :
      s ∈ (fullSubcategory Z (Q (idx (Z.map (v n.unop).op s)))).obj n :=
    mem_of_vertex (hQ _) (n := n.unop) (v _) (h₁ _)
  have uniq {n : SimplexCategoryᵒᵖ} (s : Z.obj n) (i : I)
      (hi : s ∈ (fullSubcategory Z (Q i)).obj n) :
      (g (idx (Z.map (v n.unop).op s))).app n ⟨s, mem s⟩ = (g i).app n ⟨s, hi⟩ := by
    have : i = idx (Z.map (v n.unop).op s) :=
      h₂ _ _ ((mem_fullSubcategory_obj (Q i) s).1 hi _)
    subst this
    rfl
  refine ⟨{ app n := ↾fun s ↦ (g (idx (Z.map (v n.unop).op s))).app n ⟨s, mem s⟩
            naturality := fun m n f ↦ ?_ }, fun i ↦ ?_, fun G hG ↦ ?_⟩
  · ext s
    refine (uniq (Z.map f s) (idx (Z.map (v m.unop).op s))
      ((fullSubcategory Z _).map f (mem s))).trans ?_
    exact ConcreteCategory.congr_hom ((g (idx (Z.map (v m.unop).op s))).naturality f) ⟨s, mem s⟩
  · ext n ⟨s, hs⟩
    exact uniq s i hs
  · ext n s
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hG _) n) ⟨s, mem s⟩

/-- Two maps out of a disjoint union are homotopic if they are homotopic on each part. -/
theorem nonempty_homotopy_of_parts
    (hQ : ∀ i ⦃s t : Z _⦋0⦌⦄, Edge s t → (Q i (.mk s) ↔ Q i (.mk t)))
    (hu : ∀ s : Z _⦋0⦌, ∃! i, Q i (.mk s)) {f g : Z ⟶ W}
    (h : ∀ i, Nonempty (SSet.Homotopy ((fullSubcategory Z (Q i)).ι ≫ f)
      ((fullSubcategory Z (Q i)).ι ≫ g))) : Nonempty (SSet.Homotopy f g) := by
  have h' (i) : ∃ K : (fullSubcategory Z (Q i) : SSet.{u}) ⊗ Δ[1] ⟶ W,
      ι₀ ≫ K = (fullSubcategory Z (Q i)).ι ≫ f ∧ ι₁ ≫ K = (fullSubcategory Z (Q i)).ι ≫ g :=
    ⟨(h i).some.h, (h i).some.h₀, (h i).some.h₁⟩
  choose K h₀ h₁ using h'
  obtain ⟨G, hG, -⟩ := existsUnique_ι_comp_eq hQ hu fun i ↦
    MonoidalClosed.curry ((β_ _ _).hom ≫ K i)
  let H : Z ⊗ Δ[1] ⟶ W := (β_ _ _).hom ≫ MonoidalClosed.uncurry G
  have hH (i) : (fullSubcategory Z (Q i)).ι ▷ Δ[1] ≫ H = K i := by
    have := congrArg MonoidalClosed.uncurry (hG i)
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry] at this
    dsimp only [H]
    rw [BraidedCategory.braiding_naturality_left_assoc, this, SymmetricCategory.symmetry_assoc]
  refine ⟨simplicialHomotopyOfCylinder H ?_ ?_⟩
  · refine (existsUnique_ι_comp_eq hQ hu fun i ↦ (fullSubcategory Z (Q i)).ι ≫ f).unique
      (fun i ↦ ?_) fun _ ↦ rfl
    rw [← ι₀_comp_assoc, hH, h₀]
  · refine (existsUnique_ι_comp_eq hQ hu fun i ↦ (fullSubcategory Z (Q i)).ι ≫ g).unique
      (fun i ↦ ?_) fun _ ↦ rfl
    rw [← ι₁_comp_assoc, hH, h₁]

/-- A map of disjoint unions is a homotopy equivalence if it restricts to homotopy equivalences of
the parts. -/
theorem hasSimplicialHomotopyInverse_of_parts {P : I → ObjectProperty Y.HomotopyCategory}
    (hP : ∀ i ⦃s t : Y _⦋0⦌⦄, Edge s t → (P i (.mk s) ↔ P i (.mk t)))
    (hQ : ∀ i ⦃s t : Z _⦋0⦌⦄, Edge s t → (Q i (.mk s) ↔ Q i (.mk t)))
    (hu : ∀ s : Y _⦋0⦌, ∃! i, P i (.mk s)) (hu' : ∀ s : Z _⦋0⦌, ∃! i, Q i (.mk s)) {F : Y ⟶ Z}
    {φ : ∀ i, (fullSubcategory Y (P i) : SSet.{u}) ⟶ (fullSubcategory Z (Q i) : SSet.{u})}
    (hφ : ∀ i, φ i ≫ (fullSubcategory Z (Q i)).ι = (fullSubcategory Y (P i)).ι ≫ F)
    (h : ∀ i, HasSimplicialHomotopyInverse (φ i)) : HasSimplicialHomotopyInverse F := by
  choose ψ h₁ h₂ using h
  obtain ⟨G, hG, -⟩ := existsUnique_ι_comp_eq hQ hu' fun i ↦ ψ i ≫ (fullSubcategory Y (P i)).ι
  refine ⟨G, nonempty_homotopy_of_parts hP hu fun i ↦ ?_,
    nonempty_homotopy_of_parts hQ hu' fun i ↦ ?_⟩
  · have := homotopy_postcomp (h₁ i).some (fullSubcategory Y (P i)).ι
    rw [← reassoc_of% hφ, hG]
    simpa using this
  · have := homotopy_postcomp (h₂ i).some (fullSubcategory Z (Q i)).ι
    rw [reassoc_of% hG i, ← hφ]
    simpa using this

end HigherAlgebra.SimplicialSet
