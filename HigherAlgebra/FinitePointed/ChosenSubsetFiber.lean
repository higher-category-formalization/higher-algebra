module

public import HigherAlgebra.FinitePointed.ChosenSubset
public import HigherAlgebra.Quasicategory.NerveFiber

/-!
# Subset diagrams in the fiber of the projection

In Higher Algebra, Construction 2.4.1.4, p. 284, the diagrams for a given arity
are indexed by the opposite of the poset of subsets of the ordinary inputs.
We compute this indexing simplicial set before forming the functor category.
The comparison lies over the specified vertex and preserves the inclusion into the total nerve.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet

universe u

namespace HigherAlgebra.FinitePointed.ChosenSubset

open HigherAlgebra.Quasicategory

variable (M : FinitePointed.{u})

/-- A reverse inclusion of ordinary subsets is the arrow over the identity of `M`. -/
def fiberInclusion : (Set (ULift.{u} (Fin M.arity)))ᵒᵖ ⥤ ChosenSubset.{u} where
  obj S := mk M S.unop
  map {S T} f := ⟨𝟙 M, by
    intro i j h hj
    obtain rfl : i = j := Option.some.inj h
    exact leOfHom f.unop hj⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext (Category.id_comp _).symm

private def inputs (A : ChosenSubset.{u}) (h : A.1 = M) : Set (ULift.{u} (Fin M.arity)) :=
  h ▸ A.2

private theorem mk_inputs (A : ChosenSubset.{u}) (h : A.1 = M) :
    mk M (inputs M A h) = A := by
  subst M
  rfl

-- Over an identity the subset condition is precisely the reverse inclusion.
private theorem subset_of_vertical {A B : ChosenSubset.{u}} (f : A ⟶ B) (a : A.1 = M) (b : B.1 = M)
    (h : f.1 = eqToHom a ≫ 𝟙 M ≫ eqToHom b.symm) :
    inputs M B b ⊆ inputs M A a := by
  obtain ⟨X, S⟩ := A
  obtain ⟨Y, T⟩ := B
  change X = M at a
  change Y = M at b
  subst X Y
  rw [eqToHom_refl, Category.id_comp] at h
  exact fun i hi ↦ f.2 i i (by rw [h]; rfl) hi

-- A whole diagram over the constant diagram at M descends to the subset poset.
-- The case of a finite ordinal gives the required lift in each simplicial degree.
private theorem liftDiagram {J : Type} [SmallCategory J] (F : J ⥤ ChosenSubset.{u})
    (h : F ⋙ projection = (CategoryTheory.Functor.const J).obj M) :
    ∃ G : J ⥤ (Set (ULift.{u} (Fin M.arity)))ᵒᵖ, G ⋙ fiberInclusion M = F := by
  let a (i : J) : (F.obj i).1 = M := CategoryTheory.Functor.congr_obj h i
  let G : J ⥤ (Set (ULift.{u} (Fin M.arity)))ᵒᵖ :=
    { obj := fun i ↦ op (inputs M (F.obj i) (a i))
      map := fun {i j} f ↦ (homOfLE (subset_of_vertical M (F.map f) (a i) (a j)
        (CategoryTheory.Functor.congr_hom h f))).op }
  refine ⟨G, CategoryTheory.Functor.ext (fun i ↦ mk_inputs M (F.obj i) (a i)) ?_⟩
  intro i j f
  apply Subtype.ext
  change 𝟙 M = projection.map
    (eqToHom (mk_inputs M (F.obj i) (a i)) ≫ F.map f ≫
      eqToHom (mk_inputs M (F.obj j) (a j)).symm)
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  rw [show projection.map (F.map f) = _ from CategoryTheory.Functor.congr_hom h f]
  simp only [Functor.comp_obj, Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
    eqToHom_trans]
  exact (eqToHom_refl M _).symm

/-- The nerve of the reverse-inclusion poset computes the strict fiber over `M`.
The pullback property identifies arbitrary strings of arrows over identities. -/
theorem isPullback_nerveMap_fiberInclusion :
    IsPullback (nerveMap (fiberInclusion M)) (stdSimplex.isTerminalObj₀.{u}.from _)
      (nerveMap projection) (SSet.const (ComposableArrows.mk₀ M)) := by
  apply IsPullback.of_forall_isPullback_app
  intro n
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext x
    rfl
  · intro x y h
    apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
    intro i
    apply unop_injective
    have eq := congrArg (fun z : ComposableArrows ChosenSubset n.unop.len ↦ z.obj i) h.1
    exact eq_of_heq (Sigma.mk.inj eq).2
  · intro x y h
    obtain ⟨z, hz⟩ := liftDiagram M (J := Fin (n.unop.len + 1)) x h
    refine ⟨z, hz, ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The indexing nerve for the diagrams in the fiber at a finite pointed set. -/
noncomputable def fiberIso :
    CategoryTheory.nerve (Set (ULift.{u} (Fin M.arity)))ᵒᵖ ≅ nerveFiber (nerveMap projection) M :=
  (isPullback_nerveMap_fiberInclusion M).isoPullback

/-- The comparison includes each subset diagram into the total nerve over `M`. -/
@[reassoc (attr := simp)]
theorem fiberIso_hom_ι :
    (fiberIso.{u} M).hom ≫ nerveFiberι.{u} (nerveMap projection) M = nerveMap (fiberInclusion M) :=
  (isPullback_nerveMap_fiberInclusion M).isoPullback_hom_fst

end HigherAlgebra.FinitePointed.ChosenSubset
