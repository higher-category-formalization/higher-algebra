module

public import HigherAlgebra.FinitePointed.InverseImageMaps
public import HigherAlgebra.Operad.Cartesian.WeakCartesianStructures
public import HigherAlgebra.Quasicategory.NervePullback
import HigherAlgebra.Operad.Generalized.InertProducts
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# Families of diagrams on chosen subsets

Let `r : O ⟶ N(Fin∗)` be a map from a quasicategory. An object of the base change of `r` along the
category of finite pointed sets with a chosen subset is a pair `(x, S)` of an object `x` of `O` over
`N` and a subset `S` of the ordinary elements of `N`. Let `F` be a map from this base change to a
quasicategory `D`. Two conditions on `F` are important.

* `IsProductFamily F`: the value of `F` at `(x, S)` is the product of its values at `(x, {j})` for
  `j ∈ S`.
* `InvertsOver F W`: for a coCartesian edge `x ⟶ y` over a map `α` in `W` and a subset `T` for `y`,
  the map `F` sends the edge `(x, α⁻¹ T) ⟶ (y, T)` to an equivalence.

We compare them with conditions on the restriction of `F` to the pairs `(x, S)` where `S` contains
all elements. If `r` has coCartesian lifts of inert maps, then `F` satisfies both conditions for
inert maps if and only if it inverts one reflection from each pair `(x, S)` and its restriction is a
lax Cartesian structure.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherAlgebra.FinitePointed.ChosenSubset
open HigherAlgebra.Quasicategories (yonedaEquiv_symm_edge_map)
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge nerveEdge nerveVertex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

noncomputable section

namespace HigherAlgebra.Operad

variable {O D : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}

/-- The map `F` sends the edge `(x, α⁻¹ T) ⟶ (y, T)` to an equivalence for every coCartesian edge
`x ⟶ y` over a map `α` with the property `W` and every subset `T`. -/
def InvertsOver (F : pullback r (nerveMap projection.{u}) ⟶ D)
    (W : ∀ ⦃M N : FinitePointed.{u}⦄, (M ⟶ N) → Prop) : Prop :=
  ∀ ⦃x y : O _⦋0⦌⦄ (e : Edge x y) ⦃A B : ChosenSubset.{u}⦄ (g : A ⟶ B)
    (h : EdgeOver r e (projection.map g)), W g.1 → IsInverseImageMap g →
      IsCocartesianEdge r (SSet.yonedaEquiv.symm e.edge) → IsIso (pullbackArrow F e g h)

/-- The value of `F` at `(x, S)` is the product of its values at `(x, {j})` for `j ∈ S`. -/
def IsProductAt [D.Quasicategory] (F : pullback r (nerveMap projection.{u}) ⟶ D) (x : O _⦋0⦌)
    (A : ChosenSubset.{u}) (h : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (projection.obj A)) :
    Prop :=
  ExhibitsProduct (D := D) (X := pullbackValue F x A h)
    (Z := fun j : A.2 ↦ pullbackValue F x (ChosenSubset.mk A.1 {j.1}) h)
    fun j ↦ pullbackArrow F (Edge.id x) (toSingleton A j) (EdgeOver.id h)

/-- The value of `F` at every pair `(x, S)` is the product of its values at `(x, {j})` for
`j ∈ S`. -/
def IsProductFamily [D.Quasicategory] (F : pullback r (nerveMap projection.{u}) ⟶ D) : Prop :=
  ∀ (x : O _⦋0⦌) (A : ChosenSubset.{u})
    (h : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (projection.obj A)), IsProductAt F x A h

variable (r) in
/-- The section of the base change that sends `x` to the pair of `x` and the subset of all
elements. -/
def allInputsSection : O ⟶ pullback r (nerveMap projection.{u}) :=
  pullback.lift (𝟙 O) (r ≫ nerveMap allInputs) (by
    rw [Category.assoc, nerveMap_allInputs_projection, Category.id_comp]
    exact (Category.comp_id r).symm)

variable {x y : O _⦋0⦌} {M N : FinitePointed.{u}} (F : pullback r (nerveMap projection.{u}) ⟶ D)

/-- The section sends an object `x` to the pair of `x` and all elements. -/
theorem allInputsSection_app (h : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ M) :
    (allInputsSection r).app (op ⦋0⦌) x = pullbackVertex x (allInputs.obj M) h := by
  apply SSet.yonedaEquiv.symm.injective
  refine Eq.trans ?_ (yonedaEquiv_symm_pullbackVertex (A := allInputs.obj M) h).symm
  rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp]
  apply pullback.hom_ext
  · rw [Category.assoc, allInputsSection, pullback.lift_fst, pullback.lift_fst, Category.comp_id]
  · rw [Category.assoc, allInputsSection, pullback.lift_snd, pullback.lift_snd, ← Category.assoc,
      SSet.const_comp, SSet.const_comp, h]
    exact congrArg SSet.const (nerveMap_app_mk₀ allInputs M)

/-- The section sends an edge over `α` to the pair of this edge and `α`. -/
theorem symm_edge_comp_allInputsSection {e : Edge x y} {α : M ⟶ N} (h : EdgeOver r e α) :
    SSet.yonedaEquiv.symm e.edge ≫ allInputsSection r =
      SSet.yonedaEquiv.symm (pullbackEdge e (allInputs.map α) h).edge := by
  refine Eq.trans ?_ (yonedaEquiv_symm_pullbackEdge e (allInputs.map α) h).symm
  apply pullback.hom_ext
  · rw [Category.assoc, allInputsSection, pullback.lift_fst, pullback.lift_fst, Category.comp_id]
  · rw [Category.assoc, allInputsSection, pullback.lift_snd, pullback.lift_snd, ← Category.assoc,
      (symm_edge_comp_eq_nerveEdge_iff e α).2 h, nerveEdge_comp_nerveMap]

/-- An edge of the base change has an equivalence as its value if and only if the corresponding
morphism is an isomorphism. -/
theorem isEquivalenceEdge_pullbackEdge_iff [D.Quasicategory] {A B : ChosenSubset.{u}} (e : Edge x y)
    (g : A ⟶ B) (h : EdgeOver r e (projection.map g)) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm (pullbackEdge e g h).edge ≫ F) ↔
      IsIso (pullbackArrow F e g h) := by
  rw [← yonedaEquiv_symm_edge_map]
  exact HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _

/-- The restriction of `F` to the pairs with all elements is a lax Cartesian structure if and only
if the edges `(x, N) ⟶ (z i, ⟨1⟩)` over the maps `ρ N i` exhibit products. -/
theorem isOperadMonoid_allInputsSection_iff [D.Quasicategory] :
    IsOperadMonoid r (allInputsSection r ≫ F) ↔
      ∀ (N : FinitePointed.{u}) (x : O _⦋0⦌) (hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ N)
        (z : ULift.{u} (Fin N.arity) → O _⦋0⦌) (e : ∀ i, Edge x (z i))
          (he : ∀ i, IsCocartesianLift r (e i) (ρ N i)),
            ExhibitsProduct (D := D) (X := pullbackValue F x (allInputs.obj N) hx)
              (Z := fun i ↦ pullbackValue F (z i) (allInputs.obj _) (he i).1.target)
              fun i ↦ pullbackArrow F (e i) (allInputs.map (ρ N i)) (he i).1 := by
  rw [isOperadMonoid_iff_exhibitsProduct]
  refine forall₄_congr fun N x hx z ↦ forall₂_congr fun e he ↦ ?_
  refine (isProductCone_iff_exhibitsProduct _).symm.trans
    (Iff.trans ?_ (isProductCone_iff_exhibitsProduct _))
  refine Eq.to_iff (congrArg₂ IsProductCone ?_ (funext fun i ↦ ?_))
  · exact congrArg (F.app _) (allInputsSection_app hx)
  · rw [yonedaEquiv_symm_edge_map, yonedaEquiv_symm_edge_map, ← Category.assoc,
      symm_edge_comp_allInputsSection (he i).1]

variable {F}

/-- The value of a product family at all elements, followed by an inverted edge, gives a lax
Cartesian structure. -/
theorem IsProductFamily.isOperadMonoid [D.Quasicategory] (hF : IsProductFamily F)
    (h : InvertsOver F fun _ _ f ↦ IsInert f) :
    IsOperadMonoid r (allInputsSection r ≫ F) := by
  refine (isOperadMonoid_allInputsSection_iff F).2 fun N x hx z e he ↦ ?_
  have hi (i) : IsIso (pullbackArrow F (e i) (ofSingleton N i) (he i).1) :=
    h (e i) (ofSingleton N i) (he i).1 (isInert_ρ N i) (isInverseImageMap_ofSingleton N i) (he i).2
  have h₁ : ExhibitsProduct (D := D) (X := pullbackValue F x (allInputs.obj N) hx)
      (Z := fun i ↦ pullbackValue F x (ChosenSubset.mk N {i}) hx)
      fun i ↦ pullbackArrow F (Edge.id x) (toSingleton (allInputs.obj N) ⟨i, Set.mem_univ i⟩)
        (EdgeOver.id hx) :=
    (ExhibitsProduct.equiv_comp_iff (Equiv.Set.univ _).symm).2 (hF x (allInputs.obj N) hx)
  have h₂ (i) : pullbackArrow F (e i) (allInputs.map (ρ N i)) (he i).1 =
      pullbackArrow F (Edge.id x) (toSingleton (allInputs.obj N) ⟨i, Set.mem_univ i⟩)
        (EdgeOver.id hx) ≫ pullbackArrow F (e i) (ofSingleton N i) (he i).1 :=
    (pullbackArrow_comp F (g := toSingleton (allInputs.obj N) ⟨i, Set.mem_univ i⟩)
      (g' := ofSingleton N i) (g'' := allInputs.map (ρ N i))
      (Edge.CompStruct.idComp (e i)) (Subtype.ext (Category.id_comp _))
      (EdgeOver.id hx) (he i).1 (he i).1).symm
  exact h₁.of_iso (Iso.refl _) (fun i ↦ @asIso _ _ _ _ _ (hi i)) fun i ↦
    (h₂ i).trans (Category.id_comp _).symm

variable (F) in
/-- The map `F` sends the edge `(x, S) ⟶ (y, N)` to an equivalence for every coCartesian edge
`x ⟶ y` over an inert map to `N` that sends exactly the elements outside `S` to the basepoint. -/
def InvertsReflections : Prop :=
  ∀ ⦃x y : O _⦋0⦌⦄ (e : Edge x y) ⦃A : ChosenSubset.{u}⦄ ⦃N : FinitePointed.{u}⦄
    (g : A ⟶ allInputs.obj N) (h : EdgeOver r e (projection.map g)), IsInert g.1 →
      IsInverseImageMap g → IsCocartesianEdge r (SSet.yonedaEquiv.symm e.edge) →
        IsIso (pullbackArrow F e g h)

variable [O.Quasicategory]

/-- It is enough to invert one reflection from each pair `(x, S)`. -/
theorem invertsReflections_of_exists (H : ∀ (x : O _⦋0⦌) (A : ChosenSubset.{u}),
    r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (projection.obj A) →
      ∃ (y : O _⦋0⦌) (e : Edge x y) (N : FinitePointed.{u}) (g : A ⟶ allInputs.obj N)
        (h : EdgeOver r e (projection.map g)), IsInert g.1 ∧ IsInverseImageMap g ∧
          IsCocartesianEdge r (SSet.yonedaEquiv.symm e.edge) ∧ IsIso (pullbackArrow F e g h)) :
    InvertsReflections F := by
  have : InnerFibration r :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 inferInstance
  intro x y' e' A N' g' h' hg' hi' he'
  obtain ⟨y, e, N, g, h, hg, hi, he, hF⟩ := H x A h'.source
  obtain ⟨γ, hγ, hγ'⟩ := hi.existsUnique_factorization hg g'
  obtain ⟨δ, hδ, hδ'⟩ := hi'.existsUnique_factorization hg' g
  have h₁ : γ ≫ δ = 𝟙 N := (hi.existsUnique_factorization hg g).unique
    (by rw [Functor.map_comp, ← Category.assoc, hγ, hδ])
    ((congrArg (_ ≫ ·) (allInputs.map_id _)).trans (Category.comp_id _))
  have h₂ : δ ≫ γ = 𝟙 N' := (hi'.existsUnique_factorization hg' g').unique
    (by rw [Functor.map_comp, ← Category.assoc, hδ, hγ])
    ((congrArg (_ ≫ ·) (allInputs.map_id _)).trans (Category.comp_id _))
  have key {y y' : O _⦋0⦌} (e : Edge x y) (e' : Edge x y') {N N' : FinitePointed.{u}}
      (g : A ⟶ allInputs.obj N) (g' : A ⟶ allInputs.obj N') (h : EdgeOver r e (projection.map g))
      (h' : EdgeOver r e' (projection.map g'))
      (he : IsCocartesianEdge r (SSet.yonedaEquiv.symm e.edge)) (γ : N ⟶ N')
      (hγ : g ≫ allInputs.map γ = g') :
      ∃ u : Edge y y', EdgeOver r u γ ∧ Nonempty (Edge.CompStruct e u e') := by
    obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff g.1 γ g'.1).2 (congrArg Subtype.val hγ)
    exact HigherAlgebra.Quasicategory.exists_edge_of_compStruct he e' τ h h'
  obtain ⟨u, hu, ⟨τ⟩⟩ := key e e' g g' h h' he γ hγ
  have hγi : IsIso γ := ⟨δ, h₁, h₂⟩
  have hu' : IsIso (pullbackArrow F u (allInputs.map γ) hu) :=
    isIso_pullbackArrow F hu ((isCocartesianEdge_iff_of_compStruct τ he).2 he')
  exact pullbackArrow_comp F τ hγ h hu h' ▸ inferInstance

/-- A map that inverts reflections inverts all coCartesian edges over inert maps. -/
theorem InvertsReflections.invertsOver (hr : HasInertLifts r) (H : InvertsReflections F) :
    InvertsOver F fun _ _ f ↦ IsInert f := by
  have : InnerFibration r :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 inferInstance
  intro x y e A B g h hg hi he
  obtain ⟨N, g', hg', hi'⟩ := exists_isInverseImageMap_allInputs B
  obtain ⟨y', e', he'⟩ := hr _ _ (projection.map g') hg' y h.target
  obtain ⟨k, ⟨τ⟩⟩ := exists_compStruct e e'
  have hk : EdgeOver r k (projection.map (g ≫ g')) := EdgeOver.comp τ h he'.1
  have h₁ : IsIso (pullbackArrow F e' g' he'.1) := H e' g' he'.1 hg' hi' he'.2
  have h₂ : IsIso (pullbackArrow F k (g ≫ g') hk) := H k (g ≫ g') hk
    (IsInert.comp hg hg') (hi.comp hi') ((isCocartesianEdge_iff_of_compStruct τ he).1 he'.2)
  exact IsIso.of_isIso_fac_right (pullbackArrow_comp F τ rfl h he'.1 hk)

variable [D.Quasicategory]

/-- If `F` inverts reflections and its restriction to the pairs with all elements is a lax
Cartesian structure, then `F` is a product family. -/
theorem InvertsReflections.isProductFamily (hr : HasInertLifts r) (H : InvertsReflections F)
    (hF : IsOperadMonoid r (allInputsSection r ≫ F)) : IsProductFamily F := by
  have : InnerFibration r :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 inferInstance
  intro x A hx
  obtain ⟨N, g, hg, hi⟩ := exists_isInverseImageMap_allInputs A
  obtain ⟨y, e, he⟩ := hr _ _ (projection.map g) hg x hx
  choose z e' he' using fun i ↦ hr _ _ (ρ N i) (isInert_ρ N i) y he.1.target
  have hP := (isOperadMonoid_allInputsSection_iff F).1 hF N y he.1.target z e' he'
  obtain ⟨ε, hε⟩ := hi.exists_equiv hg
  let ε' : A.2 ≃ ULift.{u} (Fin N.arity) := ε.trans (Equiv.Set.univ _)
  have hg₁ (j : A.2) : ∃ g₁ : ChosenSubset.mk A.1 {j.1} ⟶ ChosenSubset.mk N {ε' j},
      g₁.1 = g.1 ∧ IsInverseImageMap g₁ := by
    have key (x y) (hxy : g.1.toFun (some x) = some y) (hy : y = ε' j) : x = j.1 := by
      subst hy
      exact Option.some.inj ((hg _).unique hxy (hε j))
    refine ⟨⟨g.1, key⟩, rfl, fun x ↦ ⟨?_, fun h ↦ ?_⟩⟩
    · rintro rfl
      exact ⟨_, rfl, hε j⟩
    · obtain ⟨y, hy, hxy⟩ := h
      exact key x y hxy hy
  choose g₁ hg₁ hi₁ using hg₁
  choose k τ using fun j ↦ exists_compStruct e (e' (ε' j))
  have hk (j) : EdgeOver r (k j) (projection.map (g₁ j ≫ ofSingleton N (ε' j))) := by
    have h := EdgeOver.comp (τ j).some he.1 (he' (ε' j)).1
    have h' : projection.map (g₁ j ≫ ofSingleton N (ε' j)) = projection.map g ≫ ρ N (ε' j) :=
      congrArg (· ≫ ρ N (ε' j)) (hg₁ j)
    rwa [h']
  have hF' (j) : IsIso (pullbackArrow F (k j) (g₁ j ≫ ofSingleton N (ε' j)) (hk j)) :=
    H _ _ _ (IsInert.comp ((hg₁ j).symm ▸ hg : IsInert (g₁ j).1) (isInert_ρ N _))
      ((hi₁ j).comp (isInverseImageMap_ofSingleton N _))
      ((isCocartesianEdge_iff_of_compStruct (τ j).some he.2).1 (he' (ε' j)).2)
  have he₁ : IsIso (pullbackArrow F e g he.1) := H e g he.1 hg hi he.2
  refine ((ExhibitsProduct.equiv_comp_iff ε').2 hP).of_iso (asIso (pullbackArrow F e g he.1))
    (fun j ↦ (asIso (pullbackArrow F (k j) _ (hk j))).symm) fun j ↦ ?_
  rw [← Category.assoc]
  refine (Iso.eq_comp_inv (asIso (pullbackArrow F (k j) _ (hk j)))).2 ?_
  refine (pullbackArrow_comp F (Edge.CompStruct.idComp (k j))
    (g'' := g ≫ allInputs.map (ρ N (ε' j))) (Subtype.ext ?_) _ (hk j) ?_).trans
      (pullbackArrow_comp F (g' := allInputs.map (ρ N (ε' j))) (τ j).some rfl he.1
        (he' (ε' j)).1 _).symm
  · exact (Category.id_comp _).trans (congrArg (· ≫ ρ N (ε' j)) (hg₁ j))
  · exact EdgeOver.comp (τ j).some he.1 (he' (ε' j)).1

/-- The identity of the pointed set of `A`, as a map from `A` to the inverse image of an element `t`
of `B`. -/
def toFiber {A B : ChosenSubset.{u}} (g : A ⟶ B) (t : B.2) :
    A ⟶ inverseImage (ChosenSubset.mk B.1 {t.1}) g.1 :=
  ⟨𝟙 A.1, by
    rintro x y hxy ⟨z, hz, hyz⟩
    obtain rfl : x = y := Option.some.inj hxy
    obtain rfl : z = t.1 := hz
    exact g.2 x _ hyz t.2⟩

omit [O.Quasicategory] in
/-- If the condition for a product family holds at `x`, then the value at `(x, α⁻¹ T)` is the
product of the values at `(x, α⁻¹ {t})` for `t ∈ T`. -/
theorem exhibitsProduct_toFiber {A B : ChosenSubset.{u}} (g : A ⟶ B) (hg : IsInverseImageMap g)
    (hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (projection.obj A))
    (hF : ∀ S, IsProductAt F x (ChosenSubset.mk A.1 S) hx) :
    ExhibitsProduct (D := D) (X := pullbackValue F x A hx)
      (Z := fun t : B.2 ↦ pullbackValue F x (inverseImage (ChosenSubset.mk B.1 {t.1}) g.1) hx)
      fun t ↦ pullbackArrow F (Edge.id x) (toFiber g t) (EdgeOver.id hx) := by
  let ε : (Σ t : B.2, (inverseImage (ChosenSubset.mk B.1 {t.1}) g.1).2) ≃ A.2 :=
    Equiv.ofBijective (fun s ↦ ⟨s.2.1, by
      obtain ⟨z, hz, hyz⟩ := s.2.2
      obtain rfl : z = s.1.1 := hz
      exact g.2 _ _ hyz s.1.2⟩) ⟨by
        rintro ⟨t, j, z, hz, hjz⟩ ⟨t', j', z', hz', hjz'⟩ h
        obtain rfl : j = j' := congrArg Subtype.val h
        obtain rfl : z = t.1 := hz
        obtain rfl : z' = t'.1 := hz'
        obtain rfl : t = t' := Subtype.ext (Option.some.inj (hjz.symm.trans hjz'))
        rfl, fun j ↦ by
        obtain ⟨t, ht, hjt⟩ := (hg j.1).1 j.2
        exact ⟨⟨⟨t, ht⟩, j.1, t, rfl, hjt⟩, rfl⟩⟩
  refine ExhibitsProduct.of_sigma (fun t : B.2 ↦
    hF (inverseImage (ChosenSubset.mk B.1 {t.1}) g.1).2) ?_
  have h := (ExhibitsProduct.equiv_comp_iff ε).2 (hF A.2)
  refine h.of_iso (Iso.refl _) (fun _ ↦ Iso.refl _) fun s ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact pullbackArrow_comp F (Edge.CompStruct.idCompId x) (Subtype.ext (Category.id_comp _)) _ _ _

omit [O.Quasicategory] [D.Quasicategory] in
private theorem pullbackArrow_toFiber_comp {e : Edge x y} {A B : ChosenSubset.{u}} (g : A ⟶ B)
    (h : EdgeOver r e (projection.map g)) (t : B.2) :
    pullbackArrow F (Edge.id x) (toFiber g t) (EdgeOver.id h.source) ≫
        pullbackArrow F e (lift (ChosenSubset.mk B.1 {t.1}) g.1) h =
      pullbackArrow F e g h ≫ pullbackArrow F (Edge.id y) (toSingleton B t)
        (EdgeOver.id h.target) := by
  have h' : EdgeOver r e (projection.map (g ≫ toSingleton B t)) := by
    rwa [show projection.map (g ≫ toSingleton B t) = projection.map g from Category.comp_id _]
  have h₁ : toFiber g t ≫ lift (ChosenSubset.mk B.1 {t.1}) g.1 = g ≫ toSingleton B t :=
    Subtype.ext ((Category.id_comp g.1).trans (Category.comp_id g.1).symm)
  exact (pullbackArrow_comp F (Edge.CompStruct.idComp e) h₁ (EdgeOver.id h.source) h h').trans
    (pullbackArrow_comp F (g' := toSingleton B t) (Edge.CompStruct.compId e) rfl h
      (EdgeOver.id h.target) h').symm

omit [O.Quasicategory] in
/-- If the condition for a product family holds at `x`, then it holds at the target of every edge
from `x` that is inverted for all subsets. -/
theorem isProductAt_target {e : Edge x y} {A B : ChosenSubset.{u}} (g : A ⟶ B)
    (h : EdgeOver r e (projection.map g))
    (hx : ∀ S, IsProductAt F x (ChosenSubset.mk A.1 S) h.source)
    (hF : ∀ T, IsIso (pullbackArrow F e (lift (ChosenSubset.mk B.1 T) g.1) h)) :
    IsProductAt F y B h.target := by
  let gt (t : B.2) : inverseImage (ChosenSubset.mk B.1 {t.1}) g.1 ⟶ ChosenSubset.mk B.1 {t.1} :=
    lift (ChosenSubset.mk B.1 {t.1}) g.1
  have ht (t : B.2) : IsIso (pullbackArrow F e (gt t) h) := hF {t.1}
  have hB : IsIso (pullbackArrow F e (lift B g.1) h) := hF B.2
  refine (exhibitsProduct_toFiber (lift B g.1) (isInverseImageMap_lift _ _) h.source hx).of_iso
    (@asIso _ _ _ _ _ hB).symm (fun t ↦ @asIso _ _ _ _ _ (ht t)) fun t ↦ ?_
  refine (Iso.eq_inv_comp (@asIso _ _ _ _ _ hB)).2 ?_
  exact (pullbackArrow_toFiber_comp (lift B g.1) h t).symm

/-- Suppose that the restriction of a product family to the pairs with all elements sends
coCartesian edges over active maps to `⟨1⟩` to equivalences. Then the family inverts all
coCartesian edges. -/
theorem IsProductFamily.invertsOver (hr : HasInertLifts r) (hF : IsProductFamily F)
    (H : InvertsReflections F)
    (h : ∀ ⦃N : FinitePointed.{u}⦄ (α : N ⟶ FinitePointed.obj 1), IsActive α →
      ∀ ⦃x y : O _⦋0⦌⦄ (e : Edge x y) (h : EdgeOver r e α),
        IsCocartesianEdge r (SSet.yonedaEquiv.symm e.edge) →
          IsIso (pullbackArrow F e (allInputs.map α) h)) : InvertsOver F fun _ _ _ ↦ True := by
  have : InnerFibration r :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 inferInstance
  intro x y e A B g he _ hg hc
  let gt (t : B.2) : inverseImage (ChosenSubset.mk B.1 {t.1}) g.1 ⟶ ChosenSubset.mk B.1 {t.1} :=
    lift (ChosenSubset.mk B.1 {t.1}) g.1
  suffices ht : ∀ t, IsIso (pullbackArrow F e (gt t) he) by
    refine (exhibitsProduct_toFiber g hg he.source fun S ↦ hF x _ _).isIso_of_comp
      (hF y B he.target) _ (fun t ↦ pullbackArrow F e (gt t) he) fun t ↦ ?_
    exact (pullbackArrow_toFiber_comp g he t).symm
  intro t
  obtain ⟨z, e₁, he₁⟩ := hr _ _ (ρ B.1 t.1) (isInert_ρ _ _) y he.target
  obtain ⟨N, g₂, hg₂, hi₂⟩ :=
    exists_isInverseImageMap_allInputs (inverseImage (ChosenSubset.mk B.1 {t.1}) g.1)
  obtain ⟨x', e₂, he₂⟩ := hr _ _ (projection.map g₂) hg₂ x he.source
  obtain ⟨γ, hγ, -⟩ := hi₂.existsUnique_factorization hg₂ (gt t ≫ ofSingleton B.1 t.1)
  have hγ' : IsActive γ := (isInverseImageMap_allInputs_iff γ).1
    (IsInverseImageMap.of_inert_comp
      (hγ ▸ (isInverseImageMap_lift _ _).comp (isInverseImageMap_ofSingleton _ _)) hi₂ hg₂)
  obtain ⟨k, ⟨τ⟩⟩ := exists_compStruct e e₁
  have hk : EdgeOver r k (projection.map (gt t ≫ ofSingleton B.1 t.1)) := EdgeOver.comp τ he he₁.1
  have hkc := (isCocartesianEdge_iff_of_compStruct τ hc).1 he₁.2
  obtain ⟨σ⟩ := (nerve.nonempty_compStruct_iff g₂.1 γ _).2 (congrArg Subtype.val hγ)
  obtain ⟨v, hv, ⟨τ'⟩⟩ : ∃ v : Edge x' z, EdgeOver r v γ ∧ Nonempty (Edge.CompStruct e₂ v k) :=
    HigherAlgebra.Quasicategory.exists_edge_of_compStruct he₂.2 k σ he₂.1 hk
  have h₁ : IsIso (pullbackArrow F e₁ (ofSingleton B.1 t.1) he₁.1) :=
    H _ _ _ (isInert_ρ _ _) (isInverseImageMap_ofSingleton _ _) he₁.2
  have h₂ : IsIso (pullbackArrow F e₂ g₂ he₂.1) := H _ _ _ hg₂ hi₂ he₂.2
  have h₃ : IsIso (pullbackArrow F v (allInputs.map γ) hv) :=
    h γ hγ' v hv ((isCocartesianEdge_iff_of_compStruct τ' he₂.2).2 hkc)
  have h₄ : IsIso (pullbackArrow F k (gt t ≫ ofSingleton B.1 t.1) hk) :=
    pullbackArrow_comp F τ' hγ he₂.1 hv hk ▸ inferInstance
  exact IsIso.of_isIso_fac_right
    (pullbackArrow_comp F (g' := ofSingleton B.1 t.1) τ rfl he he₁.1 hk)

end HigherAlgebra.Operad
