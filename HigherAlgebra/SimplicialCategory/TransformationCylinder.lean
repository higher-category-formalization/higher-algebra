module

public import HigherAlgebra.SimplicialCategory.NerveCocartesian
-- We need the private lemma `nerve_cylinder_ext`.
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated

/-!
# The cylinder of a simplicial transformation

Let `F` and `G` be simplicial functors from `A` to `B`, and let `η a` be a vertex of the mapping
space from `F.obj a` to `G.obj a` for each object `a`. If these vertices are natural for the
simplices of each degree, they give a homotopy from the nerve of `F` to the nerve of `G`, whose
value at an object `a` is the edge `η a` (`exists_cylinder`). The nerve of a constant simplicial
functor (`constFunctor`) is a constant map.

To compare two maps from a cylinder `K ⊗ Δ[1]` to the nerve of an ordinary category, it is enough
to compare them at both ends and at the vertices of `K` (`nerve_cylinder_hom_ext`).
-/

public section

open CategoryTheory EnrichedCategory HigherToposTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialCategory

open CoherentNerve (comp constSimplex)

variable {A B : SmallSimplicialCategory.{u}} {F G : A ⟶ B}

/-- A natural family of vertices of the mapping spaces gives a homotopy of maps of nerves. -/
theorem exists_cylinder (η : ∀ a : A, (F.obj a ⟶[SSet.{u}] G.obj a) _⦋0⦌)
    (hη : ∀ (a b : A) (n : SimplexCategoryᵒᵖ) (f : (a ⟶[SSet.{u}] b).obj n),
      comp ((F.map a b).app n f) (constSimplex (η b) n) =
        comp (constSimplex (η a) n) ((G.map a b).app n f)) :
    ∃ H : simplicialNerveFunctor.obj A ⊗ (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj B,
      ι₀ ≫ H = simplicialNerveFunctor.map F ∧ ι₁ ≫ H = simplicialNerveFunctor.map G ∧
      ∀ a : A, lift (SSet.const ((coherentNerveVertexEquiv A).symm a)) (𝟙 _) ≫ H =
        ((coherentNerveEdgeEquiv (F.obj a) (G.obj a)).symm (η a)).val := by
  let τ : GradedNatTrans (𝟙_ (Center SSet.{u})) F
      ((show A ⟶ A from 𝟙 _).comp SSet.{u} G) :=
    { app a := (SSet.unitHomEquiv _).symm (η a)
      naturality a b := by
        refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ ?_
        rintro ⟨⟨⟩, f⟩
        exact hη a b n f }
  refine ⟨coherentCollageCylinder (𝟙 A) ≫ simplicialNerveFunctor.map
    (SimplicialEnrichedCollage.desc (𝟙 A) F G τ), ?_, ?_, fun a ↦ ?_⟩
  · change coherentCylinderEndpoint _ 0 ≫ _ = _
    rw [← Category.assoc, coherentCollageCylinder_source]
    exact (simplicialNerveFunctor.map_comp _ _).symm.trans (congrArg simplicialNerveFunctor.map
      (SimplicialEnrichedCollage.sourceInclusion_comp_desc ..))
  · change coherentCylinderEndpoint _ 1 ≫ _ = _
    rw [← Category.assoc, coherentCollageCylinder_target, simplicialNerveFunctor.map_id,
      Category.id_comp]
    exact (simplicialNerveFunctor.map_comp _ _).symm.trans (congrArg simplicialNerveFunctor.map
      (SimplicialEnrichedCollage.targetInclusion_comp_desc ..))
  · rw [← Category.assoc, coherentCollageCylinder_vertical]
    let Φ := SimplicialEnrichedCollage.desc (𝟙 A) F G τ
    refine congrArg Subtype.val ((coherentNerveEdgeEquiv (F.obj a) (G.obj a)).injective
      (a₁ := (coherentCollageBridge (𝟙 A) a).map Φ) ?_)
    rw [Equiv.apply_symm_apply]
    refine (coherentNerveEdgeEquiv_naturality Φ (coherentCollageBridge (𝟙 A) a)).trans ?_
    rw [coherentNerveEdgeEquiv_coherentCollageBridge]
    exact (congrArg (SSet.unitHomEquiv _) (SimplicialEnrichedCollage.mixedEdge_desc ..)).trans
      (Equiv.apply_symm_apply _ _)

variable (A) in
/-- The constant simplicial functor with value `b`. -/
@[expose] noncomputable def constFunctor (b : B) : A ⟶ B where
  obj _ := b
  map _ _ :=
    { app n := ↾fun _ ↦ (eId SSet.{u} b).app n PUnit.unit
      naturality _ _ s := ConcreteCategory.hom_ext _ _ fun _ ↦
        NatTrans.naturality_apply (eId SSet.{u} b) s PUnit.unit }
  map_id _ := rfl
  map_comp _ _ _ := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{u} b b) n)
      ((eId SSet.{u} b).app n PUnit.unit)).symm)

/-- The nerve of a constant simplicial functor is constant. -/
theorem map_constFunctor (b : B) : simplicialNerveFunctor.map (constFunctor A b) =
    SSet.const ((coherentNerveVertexEquiv B).symm b) := by
  let T := discreteSimplicialCategory (Cat.of (ULift.{u} PUnit))
  let t : simplicialNerveFunctor.obj T _⦋0⦌ := (coherentNerveVertexEquiv T).symm ⟨⟨⟩⟩
  have h : simplicialNerveFunctor.map (constFunctor A (B := T) ⟨⟨⟩⟩) = SSet.const t := by
    rw [← cancel_mono (discreteSimplicialNerveIso (ULift.{u} PUnit)).inv]
    exact nerve_hom_ext_of_edges fun _ ↦
      nerve.ext_of_isThin (C := ULift.{u} PUnit) (funext fun _ ↦ rfl)
  refine (simplicialNerveFunctor.map_comp (constFunctor A (B := T) ⟨⟨⟩⟩)
    (constFunctor T b)).trans ?_
  rw [h, SSet.const_comp]
  refine congrArg SSet.const ((coherentNerveVertexEquiv B).injective ?_)
  rw [coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply]
  rfl

/-- Two maps from a cylinder to the nerve of an ordinary category are equal if they agree at both
ends and at the vertices. This is the same statement as `HigherAlgebra.Nerve.cylinder_ext`. -/
private theorem nerve_cylinder_hom_ext {E : Type u} [SmallCategory E] {K : SSet.{u}}
    {f g : K ⊗ (Δ[1] : SSet.{u}) ⟶ nerve E} (h₀ : ι₀ ≫ f = ι₀ ≫ g) (h₁ : ι₁ ≫ f = ι₁ ≫ g)
    (h : ∀ x : K _⦋0⦌, lift (SSet.const x) (𝟙 _) ≫ f = lift (SSet.const x) (𝟙 _) ≫ g) : f = g := by
  refine nerve_cylinder_ext (fun i ↦ ?_) h
  have hι (j : Fin 2) : K ◁ stdSimplex.δ j =
      CartesianMonoidalCategory.fst _ _ ≫
        lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j.rev)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    fin_cases j
    · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
  rw [hι, Category.assoc, Category.assoc]
  fin_cases i
  · exact congrArg (_ ≫ ·) h₁
  · exact congrArg (_ ≫ ·) h₀

end HigherAlgebra.SimplicialCategory
