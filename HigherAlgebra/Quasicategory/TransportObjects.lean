module

public import HigherAlgebra.Quasicategory.EdgeTransport
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherToposTheory.Chapter5.AccessibleProducts
import HigherToposTheory.Chapter6.ProductConnectivity

/-!
# Transport along a family of edges and objects

Let `p : X ⟶ S` be an inner fibration over a quasicategory and let `g j : T ⟶ T' j` be edges of `S`.
Let `F` be a map from the fiber over `T` to the product of the fibers over the objects `T' j`, whose
components are transports along the edges `g j`. We show that `F` is essentially surjective if every
family of objects over the `T' j` can be reached from one object over `T` by coCartesian lifts of
the edges `g j` (`essSurj_mapHomotopyCategory_of_isEdgeTransport`). We also state in terms of
edges of `X` what essential surjectivity means (`exists_invStruct_of_essSurj`).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S : SSet.{u}} {p : X ⟶ S} {J : Type u} {T : S _⦋0⦌} {T' : J → S _⦋0⦌}
  {g : ∀ j, Edge T (T' j)} {F : strictFiber p T ⟶ ∏ᶜ fun j ↦ strictFiber p (T' j)}
  {H : J → (strictFiber p T ⊗ Δ[1] ⟶ X)}

variable [S.Quasicategory] [InnerFibration p]

/-- Let the components of `F` be transports along edges `g j` with source `T`. Then `F` is
essentially surjective if every family of objects over the objects `T' j` consists of the targets of
coCartesian lifts of the edges `g j` with a common source. -/
theorem essSurj_mapHomotopyCategory_of_isEdgeTransport
    (hH : ∀ j, IsEdgeTransport p (g j) (F ≫ Pi.π _ j) (H j))
    (h : ∀ z : J → X _⦋0⦌, (∀ j, p.app (op ⦋0⦌) (z j) = T' j) →
      ∃ (y : X _⦋0⦌) (e : ∀ j, Edge y (z j)), p.app (op ⦋0⦌) y = T ∧
        ∀ j, p.app (op ⦋1⦌) (e j).edge = (g j).edge ∧
          IsCocartesianEdge p (SSet.yonedaEquiv.symm (e j).edge)) :
    (mapHomotopyCategory F).EssSurj := by
  have qf := quasicategory_strictFiber (p := p)
  refine ⟨fun V ↦ ?_⟩
  obtain ⟨w, rfl⟩ : ∃ w, HomotopyCategory.mk w = V := ⟨HomotopyCategory.objEquiv V, rfl⟩
  obtain ⟨y₀, e, hy, he⟩ := h (fun j ↦ (pullback.fst p (SSet.const (T' j))).app (op ⦋0⦌)
    ((Pi.π (fun j ↦ strictFiber p (T' j)) j).app (op ⦋0⦌) w)) fun j ↦ strictFiber_over _
  obtain ⟨y, rfl⟩ : ∃ y : (strictFiber p T) _⦋0⦌, (pullback.fst p _).app (op ⦋0⦌) y = y₀ :=
    ⟨_, HigherToposTheory.strictFiberVertex_fst p y₀ hy⟩
  refine ⟨HomotopyCategory.mk y, ?_⟩
  refine HigherToposTheory.AccessibleProducts.homotopyCategory_pi_iso_of_factors
    (fun _ ↦ inferInstance) (x := F.app (op ⦋0⦌) y) (y := w) fun j ↦ ?_
  obtain ⟨d, -, hd, hdc⟩ := (hH j).exists_edge y
  have : X.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨k, -, ⟨τ⟩, hk⟩ := exists_invStruct_of_isCocartesianEdge (p := p) d (e j) hdc (he j).2
    (hd.trans (he j).1.symm)
  obtain ⟨l, hl⟩ := exists_strictFiber_edge (a := (Pi.π (fun j ↦ strictFiber p (T' j)) j).app
    (op ⦋0⦌) (F.app (op ⦋0⦌) y)) k (hk.trans (congrArg _ (strictFiber_over _)))
      ((isCocartesianEdge_iff_of_compStruct τ hdc).2 (he j).2)
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct l).2 hl
  exact ⟨asIso (HomotopyCategory.homMk l)⟩

omit [S.Quasicategory] in
/-- If a map `F` to a product of fibers is essentially surjective, then for every family of objects
`z j` over the objects `T' j` there is an object `y` of the source such that the components of
`F(y)` are related to the objects `z j` by invertible edges of the fibers. -/
theorem exists_invStruct_of_essSurj [(mapHomotopyCategory F).EssSurj] (z : J → X _⦋0⦌)
    (hz : ∀ j, p.app (op ⦋0⦌) (z j) = T' j) :
    ∃ y : (strictFiber p T) _⦋0⦌, ∀ j, ∃ k : Edge ((pullback.fst p (SSet.const (T' j))).app (op ⦋0⦌)
      ((F ≫ Pi.π _ j).app (op ⦋0⦌) y)) (z j), Nonempty k.InvStruct ∧
        p.app (op ⦋1⦌) k.edge = S.σ 0 (T' j) := by
  have qf := quasicategory_strictFiber (p := p)
  have : (∏ᶜ fun j ↦ strictFiber p (T' j)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  choose v hv using fun j ↦ (⟨_, HigherToposTheory.strictFiberVertex_fst p (z j) (hz j)⟩ :
    ∃ v : (strictFiber p (T' j)) _⦋0⦌, (pullback.fst p _).app (op ⦋0⦌) v = z j)
  obtain ⟨w, hw⟩ := HigherToposTheory.exists_pi_simplex v
  obtain ⟨y, ⟨I⟩⟩ : ∃ y : (strictFiber p T) _⦋0⦌,
      Nonempty (HomotopyCategory.mk (F.app (op ⦋0⦌) y) ≅ HomotopyCategory.mk w) :=
    ⟨HomotopyCategory.objEquiv ((mapHomotopyCategory F).objPreimage (HomotopyCategory.mk w)),
      ⟨(mapHomotopyCategory F).objObjPreimageIso (HomotopyCategory.mk w)⟩⟩
  obtain ⟨E, hE⟩ : ∃ E : Edge (F.app (op ⦋0⦌) y) w, HomotopyCategory.homMk E = I.hom :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom I.hom
  have : IsIso (HomotopyCategory.homMk E) := hE.symm ▸ inferInstance
  obtain ⟨K⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct E).1 inferInstance
  refine ⟨y, fun j ↦ ?_⟩
  rw [← hv j, ← hw j]
  exact ⟨(E.map (Pi.π _ j)).map (pullback.fst p _), ⟨(K.map _).map _⟩, strictFiber_edge_over _⟩

end HigherAlgebra.Quasicategory
