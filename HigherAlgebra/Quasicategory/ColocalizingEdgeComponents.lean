module

public import HigherAlgebra.Quasicategory.ColocalizingEdge
public import HigherAlgebra.Quasicategory.MappingSpaceProduct
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.SimplicialSet.DisjointUnion
import HigherAlgebra.SimplicialSet.FullSubcomplexEquivalence
import HigherToposTheory.Chapter1.LocalizedKanMaps
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions

/-!
# Colocalizing edges in terms of components

Let `p : X ⟶ N(C)` be a map from a quasicategory to the nerve of an ordinary category. Suppose that
the objects `d` and `x` of `X` have components: families of edges `d ⟶ d j` and `x ⟶ x j` over the
same morphisms `r j` such that mapping spaces into `d` and `x` over a fixed morphism are the
products of the mapping spaces into the components. Let `e : d ⟶ x` be an edge over an identity,
and let the `k j : d j ⟶ x j` be edges over identities that are compatible with `e`. If all `k j`
are colocalizing, then `e` is colocalizing (`isColocalizing_of_components`).

The mapping space from an object `z` to `d` is the disjoint union of its parts over the morphisms of
`C`. Composition with `e` respects these parts. On each part it is a product of maps that are given
by composition with the `k j`.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherAlgebra.SimplicialSet (exists_fullSubcategory_hasSimplicialHomotopyInverse
  hasSimplicialHomotopyInverse_of_parts nonempty_homotopy_pi)
open HigherToposTheory (toKanHomotopyCategory_map_eq_iff_homotopy)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  isIso_toKanHomotopyCategory_map_iff_of_kan rightMappingSpace rightMappingSpacePostcompose
  rightMappingSpaceVertexEquiv toKanHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C] {X : SSet.{u}} {p : X ⟶ nerve C}

/-- An edge between objects of the mapping space from `z` to `y` lies over exactly one morphism. -/
private theorem existsUnique_edgeOver {z y : X _⦋0⦌} {M N : C}
    (hz : p.app (op ⦋0⦌) z = ComposableArrows.mk₀ M)
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) (s : (rightMappingSpace z y) _⦋0⦌) :
    ∃! f : M ⟶ N, EdgeOver p (rightMappingSpaceVertexEquiv z y s) f := by
  obtain ⟨f, hf⟩ := exists_edgeOver (rightMappingSpaceVertexEquiv z y s) hz hy
  exact ⟨f, hf, fun g hg ↦ hg.unique hf⟩

variable [X.Quasicategory]

/-- If composition with an edge over an identity is an equivalence on mapping spaces, then it is an
equivalence on the parts over a fixed morphism. -/
private theorem hasSimplicialHomotopyInverse_over {z a b : X _⦋0⦌} {k : Edge a b} {M N : C}
    (hz : p.app (op ⦋0⦌) z = ComposableArrows.mk₀ M) (hk : EdgeOver p k (𝟙 N))
    (h : HasSimplicialHomotopyInverse (rightMappingSpacePostcompose z k)) (f : M ⟶ N) :
    HasSimplicialHomotopyInverse
      (mappingSpaceOverPostcompose z k hk (Category.comp_id f)) := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_fullSubcategory_hasSimplicialHomotopyInverse
    (P := fun s ↦ EdgeOver p (rightMappingSpaceVertexEquiv z a (HomotopyCategory.objEquiv s)) f)
    (Q := fun s ↦ EdgeOver p (rightMappingSpaceVertexEquiv z b (HomotopyCategory.objEquiv s)) f)
    h (fun _ _ e ↦ edgeOver_iff_of_edge e) fun s ↦ by
      change EdgeOver p (rightMappingSpaceVertexEquiv z a s) f ↔ EdgeOver p
        (rightMappingSpaceVertexEquiv z b ((rightMappingSpacePostcompose z k).app _ s)) f
      refine ⟨fun hs ↦ Category.comp_id f ▸ hk.postcompose hs, fun hs ↦ ?_⟩
      obtain ⟨g, hg⟩ := exists_edgeOver (rightMappingSpaceVertexEquiv z a s) hz hk.source
      exact ((Category.comp_id g).symm.trans ((hk.postcompose hg).unique hs)) ▸ hg
  have : φ = mappingSpaceOverPostcompose z k hk (Category.comp_id f) := by
    rw [← cancel_mono (mappingSpaceOver p z b f).ι, mappingSpaceOverPostcompose_ι]
    exact hφ
  exact this ▸ hφ'

/-- Let `e : d ⟶ x` be an edge over an identity between objects with components, and let the edges
`k j` between the components be compatible with `e`. If the `k j` are colocalizing, then `e` is
colocalizing. -/
theorem isColocalizing_of_components {P : ObjectProperty X.HomotopyCategory} {J : Type u} {N : C}
    {R : J → C} {r : ∀ j, N ⟶ R j} {d x : X _⦋0⦌} {e : Edge d x} (he : EdgeOver p e (𝟙 N))
    {d' x' : J → X _⦋0⦌} {a : ∀ j, Edge d (d' j)} {b : ∀ j, Edge x (x' j)}
    {k : ∀ j, Edge (d' j) (x' j)} (ha : ∀ j, EdgeOver p (a j) (r j))
    (hb : ∀ j, EdgeOver p (b j) (r j)) (hk : ∀ j, EdgeOver p (k j) (𝟙 (R j)))
    (hd : ∀ {M : C} (f : M ⟶ N) (z : X _⦋0⦌), p.app (op ⦋0⦌) z = ComposableArrows.mk₀ M →
      IsMappingSpaceProduct p r f z d d' a)
    (hx : ∀ {M : C} (f : M ⟶ N) (z : X _⦋0⦌), p.app (op ⦋0⦌) z = ComposableArrows.mk₀ M →
      IsMappingSpaceProduct p r f z x x' b)
    (w : ∀ j, homMk e ≫ homMk (b j) = homMk (a j) ≫ homMk (k j))
    (h : ∀ j, IsColocalizing P (k j)) : IsColocalizing P e := by
  intro z hz
  obtain ⟨M, hM⟩ := ComposableArrows.mk₀_surjective (p.app (op ⦋0⦌) z)
  refine hasSimplicialHomotopyInverse_of_parts
    (fun f _ _ e ↦ edgeOver_iff_of_edge e) (fun f _ _ e ↦ edgeOver_iff_of_edge e)
    (existsUnique_edgeOver hM he.source) (existsUnique_edgeOver hM he.target)
    (φ := fun f : M ⟶ N ↦ mappingSpaceOverPostcompose z e he (Category.comp_id f))
    (fun f ↦ mappingSpaceOverPostcompose_ι z e he _) fun f ↦ ?_
  have hd' := (isMappingSpaceProduct_iff ha).1 (hd f z hM)
  have hx' := (isMappingSpaceProduct_iff hb).1 (hx f z hM)
  have hκ := LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_piMap _ fun j ↦
    hasSimplicialHomotopyInverse_over hM (hk j) (h j z hz) (f ≫ r j)
  have kan (y : J → X _⦋0⦌) :
      (∏ᶜ fun j ↦ (mappingSpaceOver p z (y j) (f ≫ r j) : SSet.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pi _ fun _ ↦ inferInstance
  have := kan d'
  have := kan x'
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at hd' hx' hκ ⊢
  rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map (Pi.lift fun j ↦
    mappingSpaceOverPostcompose (p := p) (f := f) z (b j) (hb j) rfl)), ← Functor.map_comp]
  have H := (toKanHomotopyCategory_map_eq_iff_homotopy
    (mappingSpaceOverPostcompose z e he (Category.comp_id f) ≫ Pi.lift fun j ↦
      mappingSpaceOverPostcompose (p := p) (f := f) z (b j) (hb j) rfl)
    ((Pi.lift fun j ↦ mappingSpaceOverPostcompose (p := p) (f := f) z (a j) (ha j) rfl) ≫
      Limits.Pi.map fun j ↦ mappingSpaceOverPostcompose z (k j) (hk j)
        (Category.comp_id (f ≫ r j)))).2 (nonempty_homotopy_pi fun j ↦ ?_)
  · rw [H, Functor.map_comp]
    infer_instance
  · obtain ⟨m, ⟨τ⟩⟩ := exists_compStruct e (b j)
    obtain ⟨σ⟩ := nonempty_compStruct_iff.2 ((w j).symm.trans (nonempty_compStruct_iff.1 ⟨τ⟩))
    have hm : EdgeOver p m (r j) := by simpa using he.comp τ (hb j)
    simp only [Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc]
    rw [← toKanHomotopyCategory_map_eq_iff_homotopy]
    exact ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).2
      (nonempty_homotopy_mappingSpaceOverPostcompose_comp z τ he (hb j) hm _ _ rfl)).trans
        ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).2
          (nonempty_homotopy_mappingSpaceOverPostcompose_comp z σ (ha j) (hk j) hm _ _ rfl)).symm

end HigherAlgebra.Quasicategory
