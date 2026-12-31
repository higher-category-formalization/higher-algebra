module

public import HigherAlgebra.DGCategory.Nerve.FullChainComplexes
public import HigherAlgebra.DGCategory.Nerve.UnderlyingCategory
public import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# The homotopy category of the nerve of a category of chain complexes

Let `Q` be a property of the chain complexes in a preadditive category `A`. We describe the edges
and the homotopy category of the differential graded nerve of the complexes with the property `Q`.
The edges between two complexes are the chain maps. The homotopy category is equivalent to the full
subcategory of the homotopy category of chain complexes on the complexes with the property `Q`.

First we prove a general statement. Let `D` be a differential graded category, and let `T` send
the objects of `D` to objects of a category `K`. Suppose that the morphisms in `K` between the
values of `T` are the cycles of degree `0` modulo boundaries, compatibly with identities and
composites. Then the homotopy category of the nerve of `D` has a fully faithful functor to `K`.
-/

@[expose] public section

open CategoryTheory Finset
open scoped Simplicial

universe w v u

namespace HigherAlgebra

open MappingComplex DGCategory DGNerve

namespace DGCategory.NerveModel

/-- Suppose that the morphisms in `K` between the objects `T X` are the classes of cycles of degree
`0`, compatibly with identities and composites. Then there is a fully faithful functor from the
homotopy category of the nerve to `K` that sends an edge to the class of its cycle. -/
theorem exists_fullyFaithful_functor {k : Type u} [CommRing k] {C : Type w}
    {D : DGCategory.{w, v} k C} (M : D.NerveModel) {K : Type*} [Category.{v} K] (T : C → K)
    (ε : ∀ {X Y : C}, D.HomotopyHom X Y ≃ (T X ⟶ T Y))
    (hone : ∀ X : C, ε (homotopyClass (D.oneCycle X)) = 𝟙 (T X))
    (hcomp : ∀ (X Y Z : C) (f : D.zeroCycles X Y) (g : D.zeroCycles Y Z),
      ε (homotopyClass (compCycles g f)) = ε (homotopyClass f) ≫ ε (homotopyClass g)) :
    ∃ F : M.toSSet.HomotopyCategory ⥤ K, F.Full ∧ F.Faithful ∧
      (∀ s : M.toSSet _⦋0⦌, F.obj (.mk s) = T (M.vertex s)) ∧
      ∀ (s t : M.toSSet _⦋0⦌) (E : M.toSSet.Edge s t),
        Arrow.mk (F.map (SSet.HomotopyCategory.homMk E)) =
          Arrow.mk (ε (homotopyClass (cycle E))) := by
  let : Category.{v} C := inferInstanceAs (Category (InducedCategory K T))
  let ε' {X Y : C} : D.HomotopyHom X Y ≃ (X ⟶ Y) :=
    ε.trans (InducedCategory.homEquiv (F := T)).symm
  have hone' (X : C) : ε' (homotopyClass (D.oneCycle X)) = 𝟙 X :=
    InducedCategory.hom_ext (hone X)
  have hcomp' (X Y Z : C) (f : D.zeroCycles X Y) (g : D.zeroCycles Y Z) :
      ε' (homotopyClass (compCycles g f)) = ε' (homotopyClass f) ≫ ε' (homotopyClass g) :=
    InducedCategory.hom_ext (hcomp X Y Z f g)
  let G := M.fromHomotopyCategory ε' hone' hcomp'
  let e : M.toSSet.HomotopyCategory ≌ C := .mk G (M.toHomotopyCategory ε' hone' hcomp')
    (eqToIso (M.fromHomotopyCategory_comp_toHomotopyCategory ε' hone' hcomp').symm)
    (eqToIso (M.toHomotopyCategory_comp_fromHomotopyCategory ε' hone' hcomp'))
  have : G.IsEquivalence := e.isEquivalence_functor
  let J : C ⥤ K := inducedFunctor T
  have : J.Full := InducedCategory.full T
  have : J.Faithful := InducedCategory.faithful T
  refine ⟨G ⋙ J, inferInstance, inferInstance, fun s => rfl, fun s t E => ?_⟩
  exact congrArg J.mapArrow.obj
    (M.arrowMk_fromHomotopyCategory_map ε' hone' hcomp' E (cycle E) (edge_eq_cycle E))

end DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The cycles of two chain maps have the same class exactly when the chain maps have the same
homotopy class. -/
theorem homotopyClass_chainMapEquivZeroCycles_eq_iff {X Y : ChainComplex A ℤ} (f g : X ⟶ Y) :
    (homotopyClass (chainMapEquivZeroCycles f) : (chainComplexDGCategory A).HomotopyHom X Y) =
        homotopyClass (chainMapEquivZeroCycles g) ↔
      (HomotopyCategory.quotient A (.down ℤ)).map f = (HomotopyCategory.quotient A _).map g :=
  ((homotopyClass_eq_iff _ _).trans (exists_d_eq_chainMapEquivZeroCycles_sub_iff f g)).trans
    ⟨fun ⟨h⟩ => HomotopyCategory.eq_of_homotopy f g h,
      fun h => ⟨HomotopyCategory.homotopyOfEq f g h⟩⟩

private theorem exists_homotopyHomEquiv (X Y : ChainComplex A ℤ) :
    ∃ e : (chainComplexDGCategory A).HomotopyHom X Y ≃
        ((HomotopyCategory.quotient A (.down ℤ)).obj X ⟶ (HomotopyCategory.quotient A _).obj Y),
      ∀ f : X ⟶ Y, e (homotopyClass (chainMapEquivZeroCycles f)) =
        (HomotopyCategory.quotient A _).map f := by
  have h (c : (chainComplexDGCategory A).HomotopyHom X Y) :
      ∃ f : X ⟶ Y, homotopyClass (chainMapEquivZeroCycles f) = c := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact ⟨chainMapEquivZeroCycles.symm z, congrArg _ (chainMapEquivZeroCycles.apply_symm_apply z)⟩
  choose r hr using h
  have hr' (f : X ⟶ Y) : (HomotopyCategory.quotient A _).map
      (r (homotopyClass (chainMapEquivZeroCycles f))) = (HomotopyCategory.quotient A _).map f :=
    (homotopyClass_chainMapEquivZeroCycles_eq_iff _ _).1 (hr _)
  refine ⟨Equiv.ofBijective (fun c => (HomotopyCategory.quotient A _).map (r c)) ⟨fun c c' h => ?_,
    fun g => ?_⟩, hr'⟩
  · exact (hr c).symm.trans (((homotopyClass_chainMapEquivZeroCycles_eq_iff _ _).2 h).trans (hr c'))
  · obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient A _).map_surjective g
    exact ⟨_, hr' f⟩

variable {Q : ObjectProperty (ChainComplex A ℤ)}

/-- The chain maps between two complexes with the property `Q` are the cycles of degree `0`. -/
noncomputable def fullChainMapEquivZeroCycles {X Y : Q.FullSubcategory} :
    (X ⟶ Y) ≃ (fullChainComplexDGCategory Q).zeroCycles X Y :=
  Q.fullyFaithfulι.homEquiv.trans chainMapEquivZeroCycles

/-- The complexes with the property `Q` form the underlying category of their differential graded
category. -/
noncomputable def fullChainComplexUnderlyingCategory (Q : ObjectProperty (ChainComplex A ℤ)) :
    (fullChainComplexDGCategory Q).UnderlyingCategory where
  equiv := fullChainMapEquivZeroCycles
  equiv_id X := chainMapEquivZeroCycles_id X.obj
  equiv_comp f g := chainMapEquivZeroCycles_comp f.hom g.hom

/-- The family of a chain of maps of complexes with the property `Q`, in each degree. -/
theorem ofComposableArrows_fullChainMapEquivZeroCycles {n : ℕ}
    (F : ComposableArrows Q.FullSubcategory n) :
    ofComposableArrows (D := fullChainComplexDGCategory Q) fullChainMapEquivZeroCycles F =
      ⟨F.obj, fun I {a b} {m} h k =>
        if hI : #I = 2 then
          (F.map (homOfLE h.2.2.1.le)).hom.f k ≫ ((F.obj b).obj.XIsoOfEq (by grind)).hom
        else 0⟩ :=
  ofInduced_injective (fullSubcategory_obj_injective Q)
    (ofComposableArrows_chainMapEquivZeroCycles ((Q.ι.mapComposableArrows n).obj F))

namespace DGCategory.NerveModel

variable (M : (fullChainComplexDGCategory Q).NerveModel)

/-- The edges of the nerve of the complexes with the property `Q` are the chain maps. -/
noncomputable def edgeEquivFullChainMap (x y : M.toSSet _⦋0⦌) :
    M.toSSet.Edge x y ≃ (M.vertex x ⟶ M.vertex y) :=
  (Equiv.ofBijective _ (cycle_bijective x y)).trans fullChainMapEquivZeroCycles.symm

variable {M}

/-- The cycle of an edge is that of its chain map. -/
theorem fullChainMapEquivZeroCycles_edgeEquivFullChainMap {x y : M.toSSet _⦋0⦌}
    (E : M.toSSet.Edge x y) :
    fullChainMapEquivZeroCycles (M.edgeEquivFullChainMap x y E) = cycle E :=
  fullChainMapEquivZeroCycles.apply_symm_apply _

/-- The family of an edge is the family of its chain map. -/
theorem equiv_edge_eq_ofComposableArrows_fullChainMap {x y : M.toSSet _⦋0⦌}
    (E : M.toSSet.Edge x y) :
    (M.equiv 1 E.edge).1 = ofComposableArrows fullChainMapEquivZeroCycles
      (ComposableArrows.mk₁ (M.edgeEquivFullChainMap x y E)) := by
  refine edgeData_bijective.1 ((edge_eq_cycle E).trans ?_)
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
  rw [← fullChainMapEquivZeroCycles_edgeEquivFullChainMap]
  exact (ofComposableArrows_pair _ (ComposableArrows.mk₁ (M.edgeEquivFullChainMap x y E))
    hasEnds_edge).symm

variable (M) in
/-- The homotopy category of the nerve of the complexes with the property `Q` is a full subcategory
of the homotopy category of chain complexes. Its objects are the complexes with the property `Q`,
and the morphism of an edge is the homotopy class of its chain map. -/
theorem exists_functor_homotopyCategory_of_chainComplexes :
    ∃ F : M.toSSet.HomotopyCategory ⥤ HomotopyCategory A (.down ℤ),
      F.Full ∧ F.Faithful ∧ Function.Injective F.obj ∧
      (∀ s : M.toSSet _⦋0⦌, F.obj (.mk s) = (HomotopyCategory.quotient A _).obj (M.vertex s).obj) ∧
      (∀ K, (∃ s, F.obj s = (HomotopyCategory.quotient A _).obj K) ↔ Q K) ∧
      ∀ (s t : M.toSSet _⦋0⦌) (E : M.toSSet.Edge s t),
        Arrow.mk (F.map (SSet.HomotopyCategory.homMk E)) =
          Arrow.mk ((HomotopyCategory.quotient A _).map (M.edgeEquivFullChainMap s t E).hom) := by
  choose ε hε using exists_homotopyHomEquiv (A := A)
  have hone (X : Q.FullSubcategory) : ε X.obj X.obj (homotopyClass
      ((fullChainComplexDGCategory Q).oneCycle X)) = 𝟙 _ := by
    refine Eq.trans (congrArg (fun c => ε _ _ (homotopyClass c)) (Subtype.ext ?_))
      ((hε _ _ (𝟙 X.obj)).trans (CategoryTheory.Functor.map_id _ _))
    exact (chainMapEquivZeroCycles_id X.obj).symm
  have hcomp (X Y Z : Q.FullSubcategory) (f : (fullChainComplexDGCategory Q).zeroCycles X Y)
      (g : (fullChainComplexDGCategory Q).zeroCycles Y Z) :
      ε X.obj Z.obj (homotopyClass (compCycles g f)) =
        ε X.obj Y.obj (homotopyClass f) ≫ ε Y.obj Z.obj (homotopyClass g) := by
    obtain ⟨f, rfl⟩ := chainMapEquivZeroCycles.surjective f
    obtain ⟨g, rfl⟩ := chainMapEquivZeroCycles.surjective g
    refine Eq.trans (congrArg (fun c => ε _ _ (homotopyClass c)) (Subtype.ext ?_))
      ((hε _ _ (f ≫ g)).trans ((CategoryTheory.Functor.map_comp _ _ _).trans
        (congrArg₂ (· ≫ ·) (hε _ _ f) (hε _ _ g)).symm))
    exact (chainMapEquivZeroCycles_comp f g).symm
  obtain ⟨F, hF, hF', hobj, hmap⟩ := M.exists_fullyFaithful_functor
    (fun K => (HomotopyCategory.quotient A (.down ℤ)).obj K.obj) (fun {X Y} => ε X.obj Y.obj)
    hone hcomp
  have hinj {K L} (h : (HomotopyCategory.quotient A (.down ℤ)).obj K =
      (HomotopyCategory.quotient A _).obj L) : K = L := congrArg (fun X => X.as) h
  refine ⟨F, hF, hF', fun s t h => ?_, hobj, fun K => ⟨?_, fun hK => ?_⟩, fun s t E => ?_⟩
  · exact congrArg SSet.HomotopyCategory.mk (M.vertex_bijective.1
      (ObjectProperty.FullSubcategory.ext
        (hinj ((hobj s.as.as).symm.trans (h.trans (hobj t.as.as))))))
  · rintro ⟨s, hs⟩
    exact hinj ((hobj s.as.as).symm.trans hs) ▸ (M.vertex s.as.as).property
  · obtain ⟨s, hs⟩ := M.vertex_bijective.2 ⟨K, hK⟩
    exact ⟨.mk s, (hobj s).trans (congrArg (fun L : Q.FullSubcategory =>
      (HomotopyCategory.quotient A _).obj L.obj) hs)⟩
  · refine (hmap s t E).trans (congrArg Arrow.mk ?_)
    rw [← fullChainMapEquivZeroCycles_edgeEquivFullChainMap]
    exact hε _ _ _

end DGCategory.NerveModel

end HigherAlgebra
