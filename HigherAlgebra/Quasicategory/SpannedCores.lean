module

public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
public import HigherToposTheory.Chapter2.SimplicialSubcategoryNerve
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EquivalenceCore
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter3.CatInfinity
import HigherToposTheory.Chapter4.GeometricUniverseLift
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence

/-!
# Mapping spaces and cores of full subcategories

Let `M` be an ∞-category and let `K` be a simplicial set that is contained in the largest Kan
complex of `M`. Suppose that `K` contains the largest Kan complex of the full subcategory of `M`
given by a property `P`. Then this Kan complex is spanned by the vertices of `K` with the property
`P` (`exists_iso_equivalenceCore_fullSubcategory`). It follows that an equivalence between full
subcategories gives a weak homotopy equivalence between the parts of `K` and `K'` that are spanned
by the vertices with the given properties (`exists_weakEquivalence_vertexSpannedSubcomplex`).

The simplicial set `K` may lie in a larger universe. In the applications `K` is a mapping space of a
simplicial category of ∞-categories.
-/

public section

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherAlgebra.Quasicategory

/-- Two simplicial sets that are contained in a third one and have the same simplices there are
isomorphic. -/
private theorem exists_iso_of_range_eq {A B T : SSet.{u}} (a : A ⟶ T) (b : B ⟶ T) [Mono a] [Mono b]
    (h : Subcomplex.range a = Subcomplex.range b) : ∃ e : A ≅ B, e.hom ≫ b = a := by
  let e := asIso (Subcomplex.toRange a) ≪≫ Subcomplex.eqToIso h ≪≫
    (asIso (Subcomplex.toRange b)).symm
  refine ⟨e, ?_⟩
  have hb : inv (Subcomplex.toRange b) ≫ b = (Subcomplex.range b).ι := by
    rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
  simp only [e, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, Category.assoc, hb]
  exact (congrArg (_ ≫ ·) (Subcomplex.homOfLE_ι h.le)).trans (Subcomplex.toRange_ι a)

variable {M M' : SSet.{u}} [M.Quasicategory] [M'.Quasicategory]

/-- A simplex of a full subcategory lies in the largest Kan complex of the full subcategory if and
only if it lies in the largest Kan complex of the ∞-category. -/
theorem mem_equivalenceCore_fullSubcategory_iff (P : ObjectProperty M.HomotopyCategory)
    {n : SimplexCategoryᵒᵖ} (s : (fullSubcategory M P : SSet.{u}).obj n) :
    s ∈ (equivalenceCore (fullSubcategory M P : SSet.{u})).obj n ↔
      s.1 ∈ (equivalenceCore M).obj n := by
  have := fullSubcategory_quasicategory P
  have := (isFullyFaithful_fullSubcategory_ι P).ordinary.some.reflectsIsomorphisms
  refine forall_congr' fun θ ↦ ?_
  have h₁ := (edge_mem_equivalenceCore_iff (s := M.map θ.op s.1)).symm.trans
    (edge_mem_equivalenceCore_iff_isIso_homMk (Edge.mk' (M.map θ.op s.1)))
  have h₂ := (edge_mem_equivalenceCore_iff
    (s := (fullSubcategory M P : SSet.{u}).map θ.op s)).symm.trans
      (edge_mem_equivalenceCore_iff_isIso_homMk
        (Edge.mk' ((fullSubcategory M P : SSet.{u}).map θ.op s)))
  exact h₂.trans ((isIso_iff_of_reflects_iso _
    (SSet.mapHomotopyCategory (fullSubcategory M P).ι)).symm.trans h₁.symm)

omit [M.Quasicategory] [M'.Quasicategory] in
/-- The change of universe preserves monomorphisms of simplicial sets. -/
theorem mono_uliftFunctor_map (f : M ⟶ M') [Mono f] :
    Mono ((SSet.uliftFunctor.{v, u}).map f) := by
  have : ∀ d, Mono (((SSet.uliftFunctor.{v, u}).map f).app d) := by
    intro d
    rw [CategoryTheory.mono_iff_injective]
    exact fun x y hxy ↦ ULift.down_injective
      ((CategoryTheory.mono_iff_injective (f.app d)).1 inferInstance (congrArg ULift.down hxy))
  exact NatTrans.mono_of_mono_app _

/-- Let `K` be contained in the largest Kan complex of `M`, and suppose that `K` contains the
simplices of this Kan complex whose vertices have the property `P`. Then the vertices of `K` with
the property `P` span the largest Kan complex of the full subcategory given by `P`. -/
theorem exists_iso_equivalenceCore_fullSubcategory {K : SSet.{max u v}}
    (h : K ⟶ (SSet.uliftFunctor.{v, u}).obj M) [Mono h] (P : ObjectProperty M.HomotopyCategory)
    (h₁ : ∀ n (x : K.obj n), (h.app n x).down ∈ (equivalenceCore M).obj n)
    (h₂ : ∀ n, ∀ s ∈ (equivalenceCore M).obj n, s ∈ (fullSubcategory M P).obj n →
      ULift.up s ∈ (Subcomplex.range h).obj n)
    (R : K _⦋0⦌ → Prop) (hR : ∀ x, R x ↔ P (HomotopyCategory.mk (h.app (op ⦋0⦌) x).down)) :
    ∃ e : (vertexSpannedSubcomplex R : SSet.{max u v}) ≅
        (SSet.uliftFunctor.{v, u}).obj (equivalenceCore (fullSubcategory M P : SSet.{u})),
      e.hom ≫ (SSet.uliftFunctor.{v, u}).map
          ((equivalenceCore (fullSubcategory M P : SSet.{u})).ι ≫ (fullSubcategory M P).ι) =
        (vertexSpannedSubcomplex R).ι ≫ h := by
  have := mono_uliftFunctor_map.{u, v}
    ((equivalenceCore (fullSubcategory M P : SSet.{u})).ι ≫ (fullSubcategory M P).ι)
  refine exists_iso_of_range_eq _ _ (le_antisymm ?_ ?_)
  · rintro n _ ⟨⟨x, hx⟩, rfl⟩
    have hx' : (h.app n x).down ∈ (fullSubcategory M P).obj n := by
      rw [mem_fullSubcategory_obj]
      intro i
      have hn := ConcreteCategory.congr_hom (C := Type (max u v)) (h.naturality i.op) x
      have hi := (hR _).1 (hx i)
      exact cast (congrArg (fun t ↦ P (HomotopyCategory.mk t)) (congrArg ULift.down hn)) hi
    exact ⟨ULift.up ⟨⟨_, hx'⟩, (mem_equivalenceCore_fullSubcategory_iff P _).2 (h₁ n x)⟩, rfl⟩
  · rintro n _ ⟨⟨s, hs⟩, rfl⟩
    obtain ⟨x, hx⟩ := h₂ n s.1 ((mem_equivalenceCore_fullSubcategory_iff P _).1 hs) s.2
    refine ⟨⟨x, fun i ↦ (hR _).2 ?_⟩, hx⟩
    have hn := ConcreteCategory.congr_hom (C := Type (max u v)) (h.naturality i.op) x
    have hs' := (mem_fullSubcategory_obj P _).1 s.2 i
    refine cast (congrArg (fun t ↦ P (HomotopyCategory.mk t)) (congrArg ULift.down
      (hn.trans (congrArg (((SSet.uliftFunctor.{v, u}).obj M).map i.op) hx)).symm)) hs'

/-- An isomorphism is a weak homotopy equivalence. -/
private theorem of_isIso {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] :
    simplicialGeometricWeakEquivalences f :=
  MorphismProperty.of_isIso _ f

/-- **Equivalences between spanned mapping spaces.** Let `K` and `K'` be contained in the largest
Kan complexes of `M` and `M'`, and let `ψ` be an equivalence between the full subcategories of `M`
and `M'` given by the properties `P` and `P'`. Let `k : K ⟶ K'` be a map that agrees with `ψ` after
composition with a monomorphism `j` from `M'` to a simplicial set `T`. Then `k` restricts to a weak
homotopy equivalence between the simplicial subsets spanned by the vertices with the properties `P`
and `P'`. -/
theorem exists_weakEquivalence_vertexSpannedSubcomplex {K K' T : SSet.{max u v}}
    (h : K ⟶ (SSet.uliftFunctor.{v, u}).obj M) (h' : K' ⟶ (SSet.uliftFunctor.{v, u}).obj M')
    [Mono h] [Mono h'] (P : ObjectProperty M.HomotopyCategory)
    (P' : ObjectProperty M'.HomotopyCategory)
    (h₁ : ∀ n (x : K.obj n), (h.app n x).down ∈ (equivalenceCore M).obj n)
    (h₂ : ∀ n, ∀ s ∈ (equivalenceCore M).obj n, s ∈ (fullSubcategory M P).obj n →
      ULift.up s ∈ (Subcomplex.range h).obj n)
    (h₁' : ∀ n (x : K'.obj n), (h'.app n x).down ∈ (equivalenceCore M').obj n)
    (h₂' : ∀ n, ∀ s ∈ (equivalenceCore M').obj n, s ∈ (fullSubcategory M' P').obj n →
      ULift.up s ∈ (Subcomplex.range h').obj n)
    (R : K _⦋0⦌ → Prop) (hR : ∀ x, R x ↔ P (HomotopyCategory.mk (h.app (op ⦋0⦌) x).down))
    (R' : K' _⦋0⦌ → Prop) (hR' : ∀ x, R' x ↔ P' (HomotopyCategory.mk (h'.app (op ⦋0⦌) x).down))
    (ψ : (fullSubcategory M P : SSet.{u}) ⟶ (fullSubcategory M' P' : SSet.{u}))
    (hψ : categoricalEquivalences ψ) (k : K ⟶ K')
    (s : (SSet.uliftFunctor.{v, u}).obj M ⟶ T) (j : (SSet.uliftFunctor.{v, u}).obj M' ⟶ T)
    (hj : Mono j) (hk : k ≫ h' ≫ j = h ≫ s)
    (hs : (SSet.uliftFunctor.{v, u}).map (ψ ≫ (fullSubcategory M' P').ι) ≫ j =
      (SSet.uliftFunctor.{v, u}).map (fullSubcategory M P).ι ≫ s) :
    ∃ f : (vertexSpannedSubcomplex R : SSet.{max u v}) ⟶
        (vertexSpannedSubcomplex R' : SSet.{max u v}),
      f ≫ (vertexSpannedSubcomplex R').ι = (vertexSpannedSubcomplex R).ι ≫ k ∧
        simplicialGeometricWeakEquivalences f := by
  obtain ⟨e, he⟩ := exists_iso_equivalenceCore_fullSubcategory h P h₁ h₂ R hR
  obtain ⟨e', he'⟩ := exists_iso_equivalenceCore_fullSubcategory h' P' h₁' h₂' R' hR'
  refine ⟨e.hom ≫ (SSet.uliftFunctor.{v, u}).map (equivalenceCoreMap ψ) ≫ e'.inv, ?_, ?_⟩
  · have := mono_comp h' j
    let L := SSet.uliftFunctor.{v, u}
    refine (cancel_mono (h' ≫ j)).1 ?_
    have h₃ : e'.inv ≫ (vertexSpannedSubcomplex R').ι ≫ h' = L.map
        ((equivalenceCore (fullSubcategory M' P' : SSet.{u})).ι ≫ (fullSubcategory M' P').ι) := by
      rw [← he', Iso.inv_hom_id_assoc]
    have h₄ : equivalenceCoreMap ψ ≫ (equivalenceCore (fullSubcategory M' P' : SSet.{u})).ι ≫
        (fullSubcategory M' P').ι = (equivalenceCore (fullSubcategory M P : SSet.{u})).ι ≫
          ψ ≫ (fullSubcategory M' P').ι := equivalenceCoreMap_ι_assoc _ _
    simp only [Category.assoc]
    rw [hk, reassoc_of% h₃, ← Functor.map_comp_assoc, h₄, Functor.map_comp_assoc, hs,
      ← Functor.map_comp_assoc, reassoc_of% he]
  · refine MorphismProperty.comp_mem _ _ _ (of_isIso e.hom)
      (MorphismProperty.comp_mem _ _ _ ?_ (of_isIso e'.inv))
    have h₅ : (SSet.uliftFunctor.{v, u}).map (equivalenceCoreMap ψ) =
        (uliftEquivalenceCoreIso _).inv ≫
          equivalenceCoreMap ((SSet.uliftFunctor.{v, u}).map ψ) ≫
            (uliftEquivalenceCoreIso _).hom := by
      rw [Iso.eq_inv_comp]
      rfl
    have := fullSubcategory_quasicategory P
    have := fullSubcategory_quasicategory P'
    have := (quasicategory_ulift_iff.{u, v} (fullSubcategory M P : SSet.{u})).2 inferInstance
    have := (quasicategory_ulift_iff.{u, v} (fullSubcategory M' P' : SSet.{u})).2 inferInstance
    rw [h₅]
    exact MorphismProperty.comp_mem _ _ _ (of_isIso _) (MorphismProperty.comp_mem _ _ _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
          (categoricalEquivalences_uliftFunctor_map hψ))) (of_isIso _))

end HigherAlgebra.Quasicategory
