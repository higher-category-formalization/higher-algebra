module

public import HigherAlgebra.Operad.MonoidalSubcategory
public import HigherAlgebra.Operad.TensorFunctor
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherToposTheory.Chapter5.AccessibleProducts
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.ProductConnectivity

/-!
# Stability under operations in terms of tensor functors

Let `r : O ⟶ N(Fin∗)` be an ∞-operad and `p : X ⟶ O` a coCartesian fibration of ∞-operads. Let `T`
be a direct sum of objects `T' i` of `O` and let `f : T ⟶ U` be an edge. A tensor functor for `f`
is a map from the product of the fibers over the `T' i` to the fiber over `U`. We compute its
values by coCartesian edges with source over `T` (`IsTensorFunctor.nonempty_iso`).

Let `D` be a class of objects over `⟨1⟩` that is closed under equivalences. We show that `D` is
stable under the operations of `p` if and only if the tensor functors for the edges over active
morphisms to `⟨1⟩` carry families of objects of `D` to objects of `D`. This can be asked for one
tensor functor for each edge (`isStableUnderOperations_iff_exists`) or for all of them
(`isStableUnderOperations_iff_forall`).
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory Opposite
  SSet
open CartesianMonoidalCategory (lift snd)
open HigherAlgebra.FinitePointed (allToOne)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (
  categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
  exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X O : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
  {p : X ⟶ O} {D : X _⦋0⦌ → Prop}

/-- The definition of a tensor functor with the conditions on the transports written out. -/
theorem isTensorFunctor_iff {J : Type u} {T U : O _⦋0⦌} {T' : J → O _⦋0⦌} {g : ∀ j, Edge T (T' j)}
    {f : Edge T U} {G : (∏ᶜ fun j ↦ strictFiber p (T' j)) ⟶ strictFiber p U} :
    IsTensorFunctor p g f G ↔
      ∃ (F : ∀ j, strictFiber p T ⟶ strictFiber p (T' j)) (L : strictFiber p T ⟶ strictFiber p U),
        (∀ j, ∃ H : strictFiber p T ⊗ Δ[1] ⟶ X,
          ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F j ≫ pullback.fst _ _ ∧
          H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (g j).edge ∧
          ∀ c, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)) ∧
        (∃ H : strictFiber p T ⊗ Δ[1] ⟶ X,
          ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = L ≫ pullback.fst _ _ ∧
          H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge ∧
          ∀ c, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)) ∧
        AreHomotopic (Pi.lift F ≫ G) L := by
  have key {T U : O _⦋0⦌} (g : Edge T U) (F : strictFiber p T ⟶ strictFiber p U)
      (H : strictFiber p T ⊗ Δ[1] ⟶ X) : IsEdgeTransport p g F H ↔
        ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
          H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
          ∀ c, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H) :=
    ⟨fun ⟨h₀, h₁, h, hc⟩ ↦ ⟨h₀, h₁, h, hc⟩, fun ⟨h₀, h₁, h, hc⟩ ↦ ⟨h₀, h₁, h, hc⟩⟩
  simp only [IsTensorFunctor, key]

/-- Two coCartesian lifts of an edge with the same source have equivalent targets in the fiber. -/
private theorem nonempty_iso_of_isCocartesianEdge [O.Quasicategory] [InnerFibration p]
    {T U : O _⦋0⦌} {f : Edge T U} {x : X _⦋0⦌} {a b : (strictFiber p U) _⦋0⦌}
    {d : Edge x ((pullback.fst p (SSet.const U)).app (op ⦋0⦌) a)}
    {e : Edge x ((pullback.fst p (SSet.const U)).app (op ⦋0⦌) b)}
    (hd : p.app (op ⦋1⦌) d.edge = f.edge)
    (hdc : IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge))
    (he : p.app (op ⦋1⦌) e.edge = f.edge)
    (hec : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)) :
    Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk b) := by
  have := quasicategory_strictFiber (p := p) U
  obtain ⟨k, -, ⟨τ⟩, hk⟩ := exists_invStruct_of_isCocartesianEdge d e hdc hec (hd.trans he.symm)
  obtain ⟨l, hl⟩ := exists_strictFiber_edge k (hk.trans (congrArg _ (strictFiber_over a)))
    ((isCocartesianEdge_iff_of_compStruct τ hdc).2 hec)
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct l).2 hl
  exact ⟨asIso (HomotopyCategory.homMk l)⟩

/-- Let `G` be a tensor functor for `f : T ⟶ U`. Let `w` be an object over `T` with coCartesian
edges over the `g j` to the components of `c`, and with a coCartesian edge over `f` to `y`. Then
the value of `G` at `c` is equivalent to `y`. -/
theorem IsTensorFunctor.nonempty_iso [O.Quasicategory] [InnerFibration p] {J : Type u}
    {T U : O _⦋0⦌} {T' : J → O _⦋0⦌} {g : ∀ j, Edge T (T' j)} {f : Edge T U}
    {G : (∏ᶜ fun j ↦ strictFiber p (T' j)) ⟶ strictFiber p U} (hG : IsTensorFunctor p g f G)
    {w : (strictFiber p T) _⦋0⦌} {c : (∏ᶜ fun j ↦ strictFiber p (T' j) : SSet.{u}) _⦋0⦌}
    {y : (strictFiber p U) _⦋0⦌}
    (e : ∀ j, Edge ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) w)
      ((pullback.fst p (SSet.const (T' j))).app (op ⦋0⦌)
        ((Pi.π (fun j ↦ strictFiber p (T' j)) j).app (op ⦋0⦌) c)))
    (he : ∀ j, p.app (op ⦋1⦌) (e j).edge = (g j).edge ∧
      IsCocartesianEdge p (SSet.yonedaEquiv.symm (e j).edge))
    (d : Edge ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) w)
      ((pullback.fst p (SSet.const U)).app (op ⦋0⦌) y))
    (hd : p.app (op ⦋1⦌) d.edge = f.edge)
    (hdc : IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge)) :
    Nonempty (HomotopyCategory.mk (G.app (op ⦋0⦌) c) ≅ HomotopyCategory.mk y) := by
  have qf := quasicategory_strictFiber (p := p)
  obtain ⟨F, L, hF, ⟨_, hL⟩, hFL⟩ := hG
  obtain ⟨a⟩ : Nonempty (HomotopyCategory.mk ((Pi.lift F).app (op ⦋0⦌) w) ≅
      HomotopyCategory.mk c) := by
    refine HigherToposTheory.AccessibleProducts.homotopyCategory_pi_iso_of_factors
      (fun _ ↦ inferInstance) fun j ↦ ?_
    have : (Pi.π (fun j ↦ strictFiber p (T' j)) j).app (op ⦋0⦌) ((Pi.lift F).app (op ⦋0⦌) w) =
        (F j).app (op ⦋0⦌) w :=
      ConcreteCategory.congr_hom (congr_app (Limits.Pi.lift_comp_π F j) (op ⦋0⦌)) w
    rw [this]
    obtain ⟨e', -, he', hec⟩ := (hF j).choose_spec.exists_edge w
    exact nonempty_iso_of_isCocartesianEdge he' hec (he j).1 (he j).2
  obtain ⟨b⟩ := hFL.iso_app_zero w
  obtain ⟨e', -, he', hec⟩ := hL.exists_edge w
  obtain ⟨c⟩ := nonempty_iso_of_isCocartesianEdge he' hec hd hdc
  exact ⟨((mapHomotopyCategory G).mapIso a).symm ≪≫ b ≪≫ c⟩

/-- Membership in `D` depends only on the equivalence class in a fiber over an object over `⟨1⟩`. -/
private theorem IsRepleteClass.of_iso (hD : IsRepleteClass (p ≫ r) D) {T : O _⦋0⦌}
    (hT : r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1))
    [(strictFiber p T).Quasicategory] {a b : (strictFiber p T) _⦋0⦌}
    (i : HomotopyCategory.mk a ≅ HomotopyCategory.mk b)
    (ha : D ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) a)) :
    D ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) b) := by
  obtain ⟨k, hk⟩ : ∃ k : Edge a b, HomotopyCategory.homMk k = i.hom :=
    exists_edge_of_homotopyCategory_hom i.hom
  have : IsIso (HomotopyCategory.homMk k) := hk ▸ inferInstance
  obtain ⟨I⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).1 this
  refine hD.of_invStruct (k := k.map (pullback.fst p (SSet.const T))) ?_ ⟨I.map _⟩ ha
  exact (congrArg (r.app (op ⦋1⦌)) (strictFiber_edge_over k)).trans
    (EdgeOver.id (p := r) hT)

/-- The map `G` from a product of fibers carries families of objects of `D` to objects of `D`. -/
def PreservesClass (D : X _⦋0⦌ → Prop) {J : Type u} {T' : J → O _⦋0⦌} {U : O _⦋0⦌}
    (G : (∏ᶜ fun j ↦ strictFiber p (T' j)) ⟶ strictFiber p U) : Prop :=
  ∀ c : (∏ᶜ fun j ↦ strictFiber p (T' j) : SSet.{u}) _⦋0⦌,
    (∀ j, D ((pullback.fst p (SSet.const (T' j))).app (op ⦋0⦌)
      ((Pi.π (fun j ↦ strictFiber p (T' j)) j).app (op ⦋0⦌) c))) →
        D ((pullback.fst p (SSet.const U)).app (op ⦋0⦌) (G.app (op ⦋0⦌) c))

variable [X.Quasicategory] [O.Quasicategory]

/-- If `D` is stable under the operations of `p`, then every tensor functor for an edge over the
active morphism to `⟨1⟩` carries families of objects of `D` to objects of `D`. -/
theorem IsStableUnderOperations.preservesClass (h : IsStableUnderOperations r p D)
    (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p) (hq : IsInfinityOperad (p ≫ r))
    (hD : IsRepleteClass (p ≫ r) D) {N : FinitePointed.{u}}
    {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌} {g : ∀ i, Edge T (T' i)}
    {f : Edge T U} (hT : IsDirectSum r T' T g) (hf : EdgeOver r f (allToOne N))
    {G : (∏ᶜ fun i ↦ strictFiber p (T' i)) ⟶ strictFiber p U} (hG : IsTensorFunctor p g f G) :
    PreservesClass D G := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  have : (∏ᶜ fun i ↦ strictFiber p (T' i)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  obtain ⟨F, L, hF, ⟨_, hL⟩, hFL⟩ := hG
  intro c hc
  -- `c` is equivalent to the family of transports of an object `w` over `T`.
  have := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1
    (hr.categoricalEquivalences_lift hp hq hT hF)).1
  obtain ⟨w, ⟨i⟩⟩ : ∃ w : (strictFiber p T) _⦋0⦌, Nonempty
      (HomotopyCategory.mk ((Pi.lift F).app (op ⦋0⦌) w) ≅ HomotopyCategory.mk c) :=
    ⟨HomotopyCategory.objEquiv ((mapHomotopyCategory (Pi.lift F)).objPreimage
      (HomotopyCategory.mk c)), ⟨(mapHomotopyCategory (Pi.lift F)).objObjPreimageIso _⟩⟩
  have hFw (j) : D ((pullback.fst p (SSet.const (T' j))).app (op ⦋0⦌)
      ((F j).app (op ⦋0⦌) w)) := by
    have : (Pi.π (fun j ↦ strictFiber p (T' j)) j).app (op ⦋0⦌) ((Pi.lift F).app (op ⦋0⦌) w) =
        (F j).app (op ⦋0⦌) w :=
      ConcreteCategory.congr_hom (congr_app (Limits.Pi.lift_comp_π F j) (op ⦋0⦌)) w
    rw [← this]
    exact hD.of_iso (hT.2 j).1.target
      ((mapHomotopyCategory (Pi.π (fun j ↦ strictFiber p (T' j)) j)).mapIso i.symm) (hc j)
  choose e _ he hec using fun j ↦ (hF j).choose_spec.exists_edge w
  obtain ⟨d, -, hd, hdc⟩ := hL.exists_edge w
  have hLw : D ((pullback.fst p (SSet.const U)).app (op ⦋0⦌) (L.app (op ⦋0⦌) w)) := by
    refine h (e := e) (d := d) ?_ hec ((congrArg (r.app (op ⦋1⦌)) hd).trans hf) hdc hFw
    have hg (j) : IsCocartesianLift r ((e j).map p) (FinitePointed.ρ N j) := by
      have h := hT.2 j
      rw [IsCocartesianLift, EdgeOver, ← he j] at h
      exact h
    exact ⟨(congrArg (r.app (op ⦋0⦌)) (strictFiber_over w)).trans hT.1, hg⟩
  obtain ⟨j⟩ := hFL.iso_app_zero w
  exact hD.of_iso hf.target ((mapHomotopyCategory G).mapIso i)
    (hD.of_iso hf.target j.symm hLw)

omit [X.Quasicategory] in
/-- If for each edge over the active morphism to `⟨1⟩` some tensor functor carries families of
objects of `D` to objects of `D`, then `D` is stable under the operations of `p`. -/
theorem IsStableUnderOperations.of_exists (hp : IsCocartesianFibration p)
    (hD : IsRepleteClass (p ≫ r) D)
    (h : ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (T U : O _⦋0⦌)
      (g : ∀ i, Edge T (T' i)) (f : Edge T U), IsDirectSum r T' T g → EdgeOver r f (allToOne N) →
        ∃ G, IsTensorFunctor p g f G ∧ PreservesClass D G) : IsStableUnderOperations r p D := by
  intro N x y z e d hx he hd hdc hz
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  obtain ⟨G, hG, hG'⟩ := h N _ _ _ (fun i ↦ (e i).map p) (d.map p) hx hd
  have ex (x : X _⦋0⦌) : ∃ a : (strictFiber p (p.app (op ⦋0⦌) x)) _⦋0⦌,
      (pullback.fst p _).app (op ⦋0⦌) a = x := ⟨_, HigherToposTheory.strictFiberVertex_fst p x rfl⟩
  choose v hv using ex
  obtain ⟨c, hc⟩ := HigherToposTheory.exists_pi_simplex fun i ↦ v (z i)
  have hc' (i) := (congrArg _ (hc i)).trans (hv (z i))
  obtain ⟨j⟩ := hG.nonempty_iso (w := v x) (c := c) (y := v y)
    (fun i ↦ (e i).ofEq (hv x).symm (hc' i).symm) (fun i ↦ ⟨rfl, he i⟩)
      (d.ofEq (hv x).symm (hv y).symm) rfl hdc
  have := hD.of_iso (EdgeOver.target (p := r) (e := d.map p) hd) j
    (hG' c fun i ↦ (hc' i).symm ▸ hz i)
  rwa [hv] at this

/-- A class of objects over `⟨1⟩` is stable under the operations of `p` if and only if, for each
edge over the active morphism to `⟨1⟩`, some tensor functor carries families of objects of `D` to
objects of `D`. -/
theorem isStableUnderOperations_iff_exists (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p)
    (hq : IsInfinityOperad (p ≫ r)) (hD : IsRepleteClass (p ≫ r) D) :
    IsStableUnderOperations r p D ↔
      ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (T U : O _⦋0⦌)
        (g : ∀ i, Edge T (T' i)) (f : Edge T U), IsDirectSum r T' T g → EdgeOver r f (allToOne N) →
          ∃ G, IsTensorFunctor p g f G ∧ PreservesClass D G := by
  refine ⟨fun h N T' T U g f hT hf ↦ ?_, .of_exists hp hD⟩
  obtain ⟨G, hG⟩ := hr.exists_isTensorFunctor hp hq hT f
  exact ⟨G, hG, h.preservesClass hr hp hq hD hT hf hG⟩

/-- A class of objects over `⟨1⟩` is stable under the operations of `p` if and only if all tensor
functors for edges over the active morphism to `⟨1⟩` carry families of objects of `D` to objects
of `D`. -/
theorem isStableUnderOperations_iff_forall (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p)
    (hq : IsInfinityOperad (p ≫ r)) (hD : IsRepleteClass (p ≫ r) D) :
    IsStableUnderOperations r p D ↔
      ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (T U : O _⦋0⦌)
        (g : ∀ i, Edge T (T' i)) (f : Edge T U), IsDirectSum r T' T g → EdgeOver r f (allToOne N) →
          ∀ G, IsTensorFunctor p g f G → PreservesClass D G := by
  refine ⟨fun h N T' T U g f hT hf G hG ↦ h.preservesClass hr hp hq hD hT hf hG, fun h ↦
    .of_exists hp hD fun N T' T U g f hT hf ↦ ?_⟩
  obtain ⟨G, hG⟩ := hr.exists_isTensorFunctor hp hq hT f
  exact ⟨G, hG, h N T' T U g f hT hf G hG⟩

end HigherAlgebra.Operad
