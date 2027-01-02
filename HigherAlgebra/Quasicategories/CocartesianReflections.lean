module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.Cofinality
import HigherAlgebra.Fibrations.EdgeHomotopies
import LeanFormalizations.Quasicategories.CofinalRestriction

/-!
# Right anodyne inclusions from coCartesian edges

Let `π : K ⟶ S` be an inner fibration, and let `H` be a homotopy from the identity of `S` to a map
with values in a class of objects. Suppose that every object of `K` is the source of a coCartesian
edge over `H`. Then the inclusion of the full subcategory of `K` on the objects above this class is
right anodyne.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {K S D : SSet.{u}}

/-- There is a homotopy which starts at the identity and whose members are coCartesian edges over a
given homotopy of the base, if each of its members has a coCartesian lift. -/
private theorem exists_cocartesian_deformation {π : K ⟶ S} [InnerFibration π]
    (H : S ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ H = 𝟙 S)
    (h : ∀ x : K _⦋0⦌, ∃ e : (Δ[1] : SSet.{u}) ⟶ K, e.app _ (stdSimplex.obj₀Equiv.symm 0) = x ∧
      e ≫ π = lift (SSet.const (π.app _ x)) (𝟙 _) ≫ H ∧ IsCocartesianEdge π e) :
    ∃ G : K ⊗ Δ[1] ⟶ K, ι₀ ≫ G = 𝟙 K ∧ G ≫ π = π ▷ _ ≫ H := by
  let k : ((⊥ : K.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ K :=
    { app n := TypeCat.ofHom fun x ↦ x.1.2.elim
      naturality _ _ _ := by ext x; exact x.1.2.elim }
  obtain ⟨G, hG₀, -, hG, -⟩ := Fibrations.exists_cocartesian_homotopy (p := π) ⊥ (𝟙 K) k
    (π ▷ _ ≫ H) (by ext n x; exact x.2.elim) (by rw [ι₀_comp_assoc, h₀, Category.id_comp,
      Category.comp_id]) (by ext n x; exact x.1.2.elim) (fun v ↦ v.2.elim) fun v _ ↦ by
      obtain ⟨e, he₀, he, hc⟩ := h v
      refine ⟨e, he₀, ?_, hc⟩
      rw [he, CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
  exact ⟨G, hG₀, hG⟩

/-- Let `s : D ⟶ K` be the inclusion of the full subcategory on the objects whose image in `S`
satisfies `P`. Then `s` is right anodyne, if there are coCartesian edges from the objects of `K`
over a homotopy from the identity of `S` to a map whose values satisfy `P`. -/
theorem isRightAnodyne_of_cocartesian_edges {π : K ⟶ S} [InnerFibration π] (P : S _⦋0⦌ → Prop)
    (s : D ⟶ K) [Mono s] (hs : ∀ x : D _⦋0⦌, P (π.app _ (s.app _ x)))
    (hs' : ∀ {T : SSet.{u}} (t : T ⟶ K), (∀ x : T _⦋0⦌, P (π.app _ (t.app _ x))) →
      ∃ d : T ⟶ D, d ≫ s = t)
    (H : S ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ H = 𝟙 S) (h₁ : ∀ x : S _⦋0⦌, P ((ι₁ ≫ H).app _ x))
    (h : ∀ x : K _⦋0⦌, ∃ e : (Δ[1] : SSet.{u}) ⟶ K, e.app _ (stdSimplex.obj₀Equiv.symm 0) = x ∧
      e ≫ π = lift (SSet.const (π.app _ x)) (𝟙 _) ≫ H ∧ IsCocartesianEdge π e) :
    IsRightAnodyne s := by
  obtain ⟨G, hG₀, hG⟩ := exists_cocartesian_deformation H h₀ h
  have hπ : (ι₁ ≫ G) ≫ π = π ≫ ι₁ ≫ H := by rw [Category.assoc, hG, ι₁_comp_assoc]
  have hV (x : K _⦋0⦌) : P (π.app _ ((ι₁ ≫ G).app _ x)) := by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hπ (op ⦋0⦌)) x
    exact (congrArg P e).mpr (h₁ _)
  obtain ⟨p, hp⟩ := hs' (ι₁ ≫ G) hV
  obtain ⟨g, hg⟩ := hs' (s ▷ Δ[1] ≫ G) (by
    rintro ⟨x, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · have e := ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ (op ⦋0⦌)) (s.app _ x)
      exact (congrArg (fun y ↦ P (π.app _ y)) e).mpr (hs x)
    · exact hV (s.app _ x))
  exact (isRightAnodyne_iff_rightAnodyneExtensions s).2
    (LeanFormalizations.Quasicategories.rightAnodyneExtensions_of_deformation s p G g hG₀ hp.symm
      hg.symm)

end HigherAlgebra.Quasicategory
