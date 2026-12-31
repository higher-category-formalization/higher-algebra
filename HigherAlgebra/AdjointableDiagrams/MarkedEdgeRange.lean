module

public import HigherAlgebra.AdjointableDiagrams.IntervalFibrations
public import HigherAlgebra.SimplicialCategory.NerveLowSimplices

/-!
# Diagrams of coCartesian fibrations over the interval

We describe the edges of the nerve of a simplicial category of marked fibrations, and we determine
which edges of the ∞-category of ∞-categories over the interval lie in the ∞-category of coCartesian
fibrations over the interval.
-/

public section

open CategoryTheory HigherAlgebra.SimplicialCategory
open HigherAlgebra.CoherentNerve Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration simplicialNerveFunctor)
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver.MarkedFibration

open AdjointableDiagrams

noncomputable section

variable {S : SSet.{u}} {T T₀ T₁ : Set ((Δ[1] : SSet.{u}) ⟶ S)}

/-- The mapping space of two marked fibrations in the simplicial category of marked fibrations. -/
abbrev mappingSpace (Z Z' : MarkedFibration T) : SSet.{u + 1} :=
  EnrichedCategory.Hom (V := SSet.{u + 1}) (C := simplicialCategory T) Z Z'

/-- The vertices of the mapping spaces are the morphisms of marked simplicial sets over `S`. -/
def vertexHomEquiv (Z Z' : MarkedFibration T) :
    (mappingSpace Z Z') _⦋0⦌ ≃ (Z.1 ⟶ Z'.1) :=
  Equiv.ulift.trans ((SSet.unitHomEquiv (Z.1 ⟶[SSet.{u}] Z'.1)).symm.trans
    (eHomEquiv SSet.{u}).symm)

/-- The map of simplicial sets that belongs to a vertex of a mapping space. -/
def vertexMap {Z Z' : MarkedFibration T}
    (v : (mappingSpace Z Z') _⦋0⦌) :
    Z.1.obj.left.obj ⟶ Z'.1.obj.left.obj :=
  (vertexHomEquiv Z Z' v).hom.left.hom

/-- The vertex of the function space that belongs to a vertex of the mapping space. -/
theorem homInclusion_app_down {Z Z' : MarkedFibration T}
    (v : (mappingSpace Z Z') _⦋0⦌) :
    (homInclusion Z.1 Z'.1).app _ v.down = SSet.unitHomEquiv _ (curry' (vertexMap v)) := by
  obtain ⟨f, rfl⟩ := (vertexHomEquiv Z Z').symm.surjective v
  rw [vertexMap, Equiv.apply_symm_apply, ← eHomEquiv_comp_homInclusion]
  rfl

/-- A vertex of the mapping space is determined by its map. -/
theorem vertexMap_injective {Z Z' : MarkedFibration T} :
    Function.Injective (vertexMap (Z := Z) (Z' := Z')) := by
  intro v w h
  have : Mono ((homInclusion Z.1 Z'.1).app (op ⦋0⦌)) := inferInstance
  refine ULift.down_injective ((mono_iff_injective _).1 this ?_)
  rw [homInclusion_app_down, homInclusion_app_down, h]

/-- The map of a vertex of the mapping space is a map over the base. -/
theorem vertexMap_comp {Z Z' : MarkedFibration T}
    (v : (mappingSpace Z Z') _⦋0⦌) :
    vertexMap v ≫ Z'.1.obj.hom.hom = Z.1.obj.hom.hom :=
  congrArg (·.hom) (Over.w (vertexHomEquiv Z Z' v).hom)

/-- The map of a vertex of the mapping space preserves marked edges. -/
theorem comp_vertexMap_mem {Z Z' : MarkedFibration T}
    (v : (mappingSpace Z Z') _⦋0⦌) {e : (Δ[1] : SSet.{u}) ⟶ _}
    (he : e ∈ Z.1.obj.left.marked) : e ≫ vertexMap v ∈ Z'.1.obj.left.marked :=
  (vertexHomEquiv Z Z' v).hom.left.map_mem he

/-- Every map over the base that preserves marked edges comes from a vertex of the mapping space. -/
theorem exists_vertexMap_eq {Z Z' : MarkedFibration T} (m : Z.1.obj.left.obj ⟶ Z'.1.obj.left.obj)
    (hm : m ≫ Z'.1.obj.hom.hom = Z.1.obj.hom.hom)
    (h : ∀ e ∈ Z.1.obj.left.marked, e ≫ m ∈ Z'.1.obj.left.marked) :
    ∃ v : (mappingSpace Z Z') _⦋0⦌, vertexMap v = m :=
  ⟨(vertexHomEquiv Z Z').symm (ObjectProperty.homMk (Over.homMk ⟨m, fun {e} he ↦ h e he⟩
    (HigherToposTheory.MarkedSSet.hom_ext hm))), by
      rw [vertexMap, Equiv.apply_symm_apply]
      rfl⟩

/-- Restriction to fewer marked edges does not change the map of a vertex. -/
theorem vertexMap_restrict (h : T₀ ⊆ T₁) (h₀ : ∀ s : S _⦋0⦌, SSet.const s ∈ T₀)
    {Z Z' : MarkedFibration T₁} (v : (mappingSpace Z Z') _⦋0⦌) :
    vertexMap (Z := restrictObj h h₀ Z) (Z' := restrictObj h h₀ Z')
      (((restrict h h₀).map Z Z').app _ v) = vertexMap v := by
  have h₁ := homInclusion_app_down (Z := restrictObj h h₀ Z) (Z' := restrictObj h h₀ Z')
    (((restrict h h₀).map Z Z').app _ v)
  have h₂ : (homInclusion (restrictEdges h₀ Z.1) (restrictEdges h₀ Z'.1)).app _
      ((restrictMap h h₀ Z.1 Z'.1).app _ v.down) = (homInclusion Z.1 Z'.1).app _ v.down :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (restrictMap_comp_homInclusion h h₀ Z.1 Z'.1) (op ⦋0⦌)) v.down
  exact (curryHomEquiv'.injective ((SSet.unitHomEquiv _).injective
    (h₁.symm.trans (h₂.trans (homInclusion_app_down v)))))

section Interval

/-- An edge of the nerve lies in the image of a simplicial functor if its vertex of the mapping
space does. -/
private theorem mem_range_of_arrow {C D : HigherToposTheory.SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (s : (simplicialNerveFunctor.obj D) _⦋1⦌) {A B : C} (w : (A ⟶[SSet.{u}] B) _⦋0⦌)
    (h : (⟨F.obj A, F.obj B, (F.map A B).app _ w⟩ : Σ A B : D, (A ⟶[SSet.{u}] B) _⦋0⦌) =
      ⟨obj s 0, obj s 1, arrow s 0 1 (by decide)⟩) :
    s ∈ Set.range ((simplicialNerveFunctor.map F).app (op ⦋1⦌)) := by
  obtain ⟨t, ht⟩ := (bijective_edge C).2 ⟨A, B, w⟩
  refine ⟨t, (bijective_edge D).1 (Eq.trans ?_ h)⟩
  exact congrArg (fun x : Σ A B : C, (A ⟶[SSet.{u}] B) _⦋0⦌ ↦
    (⟨F.obj x.1, F.obj x.2.1, (F.map x.1 x.2.1).app _ x.2.2⟩ :
      Σ A B : D, (A ⟶[SSet.{u}] B) _⦋0⦌)) ht

/-- The simplicial functor that sends a coCartesian fibration over the interval to its total space
with the map to the interval. -/
abbrev forgetCocartesian : simplicialCategory (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1])) ⟶
    simplicialCategory degenerateEdges.{u} :=
  restrict (Set.subset_univ _) const_mem_degenerateEdges

/-- The map `m` over the interval is a map of coCartesian fibrations: both sides are coCartesian
fibrations and `m` preserves coCartesian edges. -/
structure IsCocartesianMap {X X' : SSet.{u}} (p : X ⟶ Δ[1]) (p' : X' ⟶ Δ[1]) (m : X ⟶ X') :
    Prop where
  source : IsCocartesianFibration p
  target : IsCocartesianFibration p'
  map_edge (e : (Δ[1] : SSet.{u}) ⟶ X) : IsCocartesianEdge p e → IsCocartesianEdge p' (e ≫ m)

private theorem isCocartesianMap_vertexMap
    {W W' : MarkedFibration (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1]))}
    (w : (mappingSpace W W') _⦋0⦌) :
    IsCocartesianMap W.1.obj.hom.hom W'.1.obj.hom.hom (vertexMap w) :=
  ⟨W.isCocartesianFibration, W'.isCocartesianFibration, fun _ he ↦
    (W'.2.2.1.le (comp_vertexMap_mem w (W.2.2.1.ge ⟨trivial, he⟩))).2⟩

private theorem exists_restrictObj_eq {Z : MarkedFibration degenerateEdges.{u}}
    (hZ : IsCocartesianFibration Z.1.obj.hom.hom) :
    ∃ W : MarkedFibration (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1])),
      restrictObj (Set.subset_univ _) const_mem_degenerateEdges W = Z :=
  have := Z.quasicategory_total
  ⟨ofCocartesianFibration _ hZ, (restrictObj_ofCocartesianFibration _ _).trans Z.ofMap_eq⟩

private theorem exists_of_isCocartesianMap (Z Z' : MarkedFibration degenerateEdges.{u})
    (v : (mappingSpace Z Z') _⦋0⦌)
    (h : IsCocartesianMap Z.1.obj.hom.hom Z'.1.obj.hom.hom (vertexMap v)) :
    ∃ (W W' : MarkedFibration (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1])))
      (w : (mappingSpace W W') _⦋0⦌),
      (⟨_, _, (forgetCocartesian.map W W').app _ w⟩ :
        Σ A B : MarkedFibration degenerateEdges.{u}, (mappingSpace A B) _⦋0⦌) = ⟨Z, Z', v⟩ := by
  obtain ⟨W, rfl⟩ := exists_restrictObj_eq h.source
  obtain ⟨W', rfl⟩ := exists_restrictObj_eq h.target
  let m : W.1.obj.left.obj ⟶ W'.1.obj.left.obj :=
    vertexMap (Z := restrictObj (Set.subset_univ _) const_mem_degenerateEdges W)
      (Z' := restrictObj (Set.subset_univ _) const_mem_degenerateEdges W') v
  obtain ⟨w, hw⟩ := exists_vertexMap_eq (Z := W) (Z' := W') m (vertexMap_comp v)
    fun e he ↦ W'.2.2.1.ge ⟨trivial, h.map_edge e (W.2.2.1.le he).2⟩
  refine ⟨W, W', w, ?_⟩
  have : (forgetCocartesian.map W W').app _ w = v :=
    vertexMap_injective ((vertexMap_restrict _ _ w).trans hw)
  exact congrArg (fun v ↦ (⟨_, _, v⟩ :
    Σ A B : MarkedFibration degenerateEdges.{u}, (mappingSpace A B) _⦋0⦌)) this

/-- The map over the interval that belongs to an edge of the nerve. -/
@[expose]
def edgeMap (s : (simplicialNerveFunctor.obj (simplicialCategory degenerateEdges.{u})) _⦋1⦌) :
    (show MarkedFibration degenerateEdges.{u} from obj s 0).1.obj.left.obj ⟶
      (show MarkedFibration degenerateEdges.{u} from obj s 1).1.obj.left.obj :=
  vertexMap (Z := obj s 0) (Z' := obj s 1) (arrow s 0 1 (by decide))

/-- An edge of the ∞-category of ∞-categories over the interval comes from the ∞-category of
coCartesian fibrations if and only if it is given by a map of coCartesian fibrations. -/
theorem mem_range_forgetCocartesian_iff
    (s : (simplicialNerveFunctor.obj (simplicialCategory degenerateEdges.{u})) _⦋1⦌) :
    s ∈ Set.range ((simplicialNerveFunctor.map forgetCocartesian).app (op ⦋1⦌)) ↔
      IsCocartesianMap (show MarkedFibration degenerateEdges.{u} from obj s 0).1.obj.hom.hom
        (show MarkedFibration degenerateEdges.{u} from obj s 1).1.obj.hom.hom (edgeMap s) := by
  constructor
  · rintro ⟨t, rfl⟩
    have h := isCocartesianMap_vertexMap (W := obj t 0) (W' := obj t 1) (arrow t 0 1 (by decide))
    have e := vertexMap_restrict (Set.subset_univ _) const_mem_degenerateEdges
      (Z := obj t 0) (Z' := obj t 1) (arrow t 0 1 (by decide))
    exact ⟨h.source, h.target, fun a ha ↦ by
      have h' := h.map_edge a ha
      rw [← e] at h'
      exact h'⟩
  · intro h
    obtain ⟨W, W', w, hw⟩ := exists_of_isCocartesianMap (obj s 0) (obj s 1) _ h
    exact mem_range_of_arrow forgetCocartesian s w hw

end Interval

end

end HigherAlgebra.MarkedOver.MarkedFibration
