module

public import HigherAlgebra.SimplicialCategory.NerveCocartesian
import HigherAlgebra.SimplicialCategory.NerveInjective

/-!
# Simplicial categories with restricted mapping spaces

Let `C` be a simplicial category, let `obj : Ω → C` be a map from a type, and choose a simplicial
subset of each mapping space from `obj a` to `obj b`. If these subsets contain the identities and
are closed under composition, they are the mapping spaces of a simplicial category with the objects
`Ω` (`MappingSubcategory.category`). It has a simplicial functor to `C`
(`MappingSubcategory.inclusion`).

We also compute a fiber of a simplicial functor to an ordinary category with at most one morphism
between two objects (`isPullback_toNerve_const`).
-/

@[expose] public section

open CategoryTheory EnrichedCategory HigherToposTheory Limits MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialCategory

/-- Simplicial subsets of the mapping spaces between the values of a map to a simplicial category.
They contain the identities and are closed under composition. -/
structure MappingSubcategory (C : SmallSimplicialCategory.{u}) (Ω : Type u) where
  /-- The object of `C` given by an element of `Ω`. -/
  obj : Ω → C
  /-- The part of the mapping space. -/
  Hom (a b : Ω) : (obj a ⟶[SSet.{u}] obj b).Subcomplex
  id_mem (a : Ω) (n : SimplexCategoryᵒᵖ) (x : (𝟙_ SSet.{u}).obj n) :
    (eId SSet.{u} (obj a)).app n x ∈ (Hom a a).obj n
  comp_mem {a b c : Ω} {n : SimplexCategoryᵒᵖ} {f : (obj a ⟶[SSet.{u}] obj b).obj n}
    {g : (obj b ⟶[SSet.{u}] obj c).obj n} (hf : f ∈ (Hom a b).obj n) (hg : g ∈ (Hom b c).obj n) :
    CoherentNerve.comp f g ∈ (Hom a c).obj n

namespace MappingSubcategory

variable {C : SmallSimplicialCategory.{u}} {Ω : Type u} (T : MappingSubcategory C Ω)

/-- The objects of the simplicial category given by `T`. -/
@[nolint unusedArguments]
def Obj (_ : MappingSubcategory C Ω) : Type u := Ω

/-- Composition is that of the ambient simplicial category. -/
noncomputable instance : EnrichedCategory SSet.{u} T.Obj where
  Hom a b := T.Hom a b
  id a := SSet.Subcomplex.lift (eId SSet.{u} (T.obj a)) (by
    rintro n _ ⟨x, rfl⟩
    exact T.id_mem a n x)
  comp a b c := SSet.Subcomplex.lift (((T.Hom a b).ι ⊗ₘ (T.Hom b c).ι) ≫ eComp SSet.{u} _ _ _) (by
    rintro n _ ⟨x, rfl⟩
    exact T.comp_mem x.1.2 x.2.2)
  id_comp a b := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun f ↦ Subtype.ext ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (EnrichedCategory.id_comp (V := SSet.{u}) (T.obj a) (T.obj b)) n) f.1
  comp_id a b := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun f ↦ Subtype.ext ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (EnrichedCategory.comp_id (V := SSet.{u}) (T.obj a) (T.obj b)) n) f.1
  assoc a b c d := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun f ↦ Subtype.ext ?_)
    have h := NatTrans.congr_app
      (EnrichedCategory.assoc (V := SSet.{u}) (T.obj a) (T.obj b) (T.obj c) (T.obj d)) n
    exact ConcreteCategory.congr_hom h
      (((T.Hom a b).ι ⊗ₘ (T.Hom b c).ι ⊗ₘ (T.Hom c d).ι).app n f)

/-- The simplicial category with the objects `Ω` and the restricted mapping spaces. -/
noncomputable abbrev category : SmallSimplicialCategory.{u} := .of SSet.{u} T.Obj

/-- The simplicial functor to the given simplicial category. -/
noncomputable def inclusion : T.category ⟶ C where
  obj := T.obj
  map a b := (T.Hom a b).ι
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- A simplicial functor to the category given by `T`, from its values on objects and on mapping
spaces in the given simplicial category. -/
noncomputable def lift {A : SmallSimplicialCategory.{u}} (o : A → Ω)
    (F : ∀ a b : A, (a ⟶[SSet.{u}] b) ⟶ (T.obj (o a) ⟶[SSet.{u}] T.obj (o b)))
    (hid : ∀ a : A, eId SSet.{u} a ≫ F a a = eId SSet.{u} (T.obj (o a)))
    (hcomp : ∀ a b c : A, eComp SSet.{u} a b c ≫ F a c = (F a b ⊗ₘ F b c) ≫ eComp SSet.{u} _ _ _)
    (hF : ∀ (a b : A) n f, (F a b).app n f ∈ (T.Hom (o a) (o b)).obj n) : A ⟶ T.category where
  obj := o
  map a b := SSet.Subcomplex.lift (F a b) (by
    rintro n _ ⟨x, rfl⟩
    exact hF a b n x)
  map_id a := (cancel_mono (T.Hom (o a) (o a)).ι).1 (hid a)
  map_comp a b c := (cancel_mono (T.Hom (o a) (o c)).ι).1 (hcomp a b c)

/-- The simplicial functor from the category given by `T` to an ordinary category with at most one
morphism between two objects. -/
noncomputable def toThin {E : Type u} [SmallCategory E] [Quiver.IsThin E] (s : Ω → E)
    (hs : ∀ a b n, ((T.Hom a b).obj n).Nonempty → Nonempty (s a ⟶ s b)) :
    T.category ⟶ discreteSimplicialCategory (Cat.of E) where
  obj := s
  map a b :=
    { app n := ↾fun f ↦ show s a ⟶ s b from (hs a b n ⟨_, f.2⟩).some
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
        Subsingleton.elim (α := s a ⟶ s b) _ _ }
  map_id a := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    Subsingleton.elim (α := s a ⟶ s a) _ _)
  map_comp a _ c := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    Subsingleton.elim (α := s a ⟶ s c) _ _)

end MappingSubcategory

/-- Let `P` be a simplicial functor to an ordinary category `E` with at most one morphism between
two objects, and let `F` be an injective fully faithful simplicial functor whose values are the
objects over `e`. Then the nerve of `F` is the fiber of the nerve of `P` over `e`. -/
theorem isPullback_toNerve_const {A B : SmallSimplicialCategory.{u}} {E : Type u} [SmallCategory E]
    [Quiver.IsThin E] (P : B ⟶ discreteSimplicialCategory (Cat.of E)) (F : A ⟶ B) (e : E)
    (hF : Function.Injective F.obj) (hP : ∀ b, CoherentNerve.baseObj P b = e ↔ ∃ a, F.obj a = b)
    (hmap : ∀ a b n, Function.Bijective ((F.map a b).app n))
    (q : simplicialNerveFunctor.obj A ⟶ Δ[0]) :
    IsPullback (simplicialNerveFunctor.map F) q (CoherentNerve.toNerve P)
      (SSet.const (ComposableArrows.mk₀ e)) := by
  have hobj {n : ℕ} (s : (simplicialNerveFunctor.obj B) _⦋n⦌) (k : Fin (n + 1)) :
      ((CoherentNerve.toNerve P).app _ s).obj k = CoherentNerve.baseObj P (s.obj ⟨⟨k⟩⟩) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (discreteSimplicialNerveIso E).inv_hom_id (op ⦋n⦌)) ((simplicialNerveFunctor.map P).app _ s)
    have h' := congrArg (fun f ↦ f.obj ⟨⟨k⟩⟩) h
    rw [NatTrans.comp_app, types_comp_apply, discreteSimplicialNerveIso_hom] at h'
    exact h'
  refine IsPullback.of_forall_isPullback_app fun ⟨n⟩ ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨ConcreteCategory.hom_ext _ _ fun s ↦ ?_, fun s t h ↦ ?_, fun s d h ↦ ?_⟩
  all_goals induction n using SimplexCategory.rec with | _ n
  · refine nerve.ext_of_isThin (funext fun k ↦ ?_)
    exact (hobj _ k).trans ((hP _).2 ⟨_, rfl⟩)
  · exact CoherentNerve.injective_map_app F hF (fun _ _ _ ↦ (hmap _ _ _).1) n h.1
  · have hs (x) : ∃ a, F.obj a = s.obj x := by
      refine (hP _).1 ((hobj s x.as.down).symm.trans ?_)
      rw [h]
      rfl
    obtain ⟨t, ht⟩ := CoherentNerve.exists_map_app_eq F hF (fun _ _ _ ↦ (hmap _ _ _).1) s
      fun x y k p ↦ by
        generalize (s.map x y).app k p = f
        obtain ⟨a, ha⟩ := hs x
        obtain ⟨b, hb⟩ := hs y
        generalize s.obj x = x' at ha f
        generalize s.obj y = y' at hb f
        subst ha hb
        obtain ⟨g, rfl⟩ := (hmap a b k).2 f
        exact ⟨a, b, g, rfl⟩
    refine ⟨t, ht, (SSet.yonedaEquiv (X := (Δ[0] : SSet.{u}))).symm.injective ?_⟩
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

end HigherAlgebra.SimplicialCategory
