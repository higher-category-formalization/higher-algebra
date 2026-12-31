module

public import HigherAlgebra.SimplicialCategory.CatInfinityFunctorComposition
public import HigherAlgebra.SimplicialCategory.FibrantArrows
public import HigherAlgebra.MarkedSimplicialSet.SubobjectFunctors

/-!
# Arrows of ∞-categories from marked fibrations

Let `W` and `W'` be two families of subobjects of the marked fibrations over `S`, and let
`i : W Z ⟶ W' Z` be inclusions of subobjects that are categorical fibrations. Then `Z ↦ i` is a
simplicial functor from the marked fibrations to the simplicial category of arrows of ∞-categories
(`SubobjectFamily.arrowFunctor`). For this we show that a categorical fibration between small
∞-categories is a fibrant arrow (`fibrantArrow`): composition with it is a Kan fibration of mapping
spaces. The main example is the inclusion of a fiber into the total space.
-/

public section

open CategoryTheory HigherAlgebra.MarkedOver Limits MonoidalCategory MonoidalClosed SSet
open HigherToposTheory (SmallQuasicategory catInfinity catInfinitySimplicial
  simplicialULiftExpComparison)
open HigherAlgebra.SimplicialCategory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

noncomputable section

namespace HigherAlgebra.AdjointableDiagrams

private abbrev L : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}

/-- A categorical fibration between small ∞-categories, as an arrow of the simplicial category of
∞-categories such that composition with it is a Kan fibration. -/
@[expose]
def fibrantArrow {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1)
    (hf : SSet.categoricalFibrations f) :
    FibrantArrow catInfinitySimplicial.{u} where
  src := quasicategoryObj C
  tgt := quasicategoryObj D
  hom := functorHom f
  mem_fibrations A := fibration_eHomWhiskerLeft_functorHom A f hf

private theorem aux {A B C D E K : SSet.{u}} {m : K ⟶ A} {a : A ⟶ B} {b : B ⟶ C} {c : A ⟶ D}
    {d : D ⟶ C} {e : C ⟶ E} (h : a ≫ b = c ≫ d) : (m ≫ a) ≫ b ≫ e = m ≫ c ≫ d ≫ e := by
  rw [Category.assoc, reassoc_of% h]

private theorem comp_aux {H H' K K' M M' N N' : SSet.{u}} {a : H ⟶ K} {b : H' ⟶ K'} {p : K ⟶ M}
    {q : K' ⟶ M'} {a' : H ⟶ M} {b' : H' ⟶ M'} {c : K ⊗ K' ⟶ N} {r : N ⟶ N'} {m : M ⊗ M' ⟶ N'}
    (ha : a ≫ p = a') (hb : b ≫ q = b') (hc : c ≫ r = (p ⊗ₘ q) ≫ m) :
    ((a ⊗ₘ b) ≫ c) ≫ r = (a' ⊗ₘ b') ≫ m := by
  rw [Category.assoc, hc, tensorHom_comp_tensorHom_assoc, ha, hb]

end HigherAlgebra.AdjointableDiagrams

namespace HigherAlgebra.MarkedOver.MarkedFibration.SubobjectFamily

open AdjointableDiagrams

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)} (W W' : SubobjectFamily T)
  (i : ∀ Z, (W.obj Z).1 ⟶ (W'.obj Z).1) (hi : ∀ Z, i Z ≫ W'.ι Z = W.ι Z)

include hi in
/-- The inclusions of the subobjects are compatible with the maps between them. -/
private theorem map_eHomWhiskerLeft (Z Z' : MarkedFibration T) :
    W.map Z Z' ≫ eHomWhiskerLeft SSet.{u + 1} (quasicategoryObj (W.obj Z)) (functorHom (i Z')) =
      W'.map Z Z' ≫
        eHomWhiskerRight SSet.{u + 1} (functorHom (i Z)) (quasicategoryObj (W'.obj Z')) := by
  have := W'.mono_homInclusion_comp_map (W.obj Z) Z'
  refine (cancel_mono (catInfinity.homInclusion (W.obj Z) (W'.obj Z') ≫
    (ihom (L.obj (W.obj Z).1)).map (L.map (W'.ι Z')))).1 ?_
  have h₁ := eHomWhiskerLeft_functorHom_homInclusion (W.obj Z) (i Z')
  have h₂ := eHomWhiskerRight_functorHom_homInclusion (i Z) (W'.obj Z')
  have h₃ : (ihom (L.obj (W.obj Z).1)).map (L.map (i Z')) ≫
      (ihom (L.obj (W.obj Z).1)).map (L.map (W'.ι Z')) =
        (ihom (L.obj (W.obj Z).1)).map (L.map (W.ι Z')) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hi]
  have h₄ : (pre (L.map (i Z))).app (L.obj (W'.obj Z').1) ≫
      (ihom (L.obj (W.obj Z).1)).map (L.map (W'.ι Z')) =
        (ihom (L.obj (W'.obj Z).1)).map (L.map (W'.ι Z')) ≫ (pre (L.map (i Z))).app _ :=
    ((pre (L.map (i Z))).naturality _).symm
  have h₅ : (pre (L.map (W'.ι Z))).app (L.obj Z'.1.obj.left.obj) ≫ (pre (L.map (i Z))).app _ =
      (pre (L.map (W.ι Z))).app _ := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← Functor.map_comp, hi]
  have hl : (W.map Z Z' ≫ eHomWhiskerLeft SSet.{u + 1} (quasicategoryObj (W.obj Z))
      (functorHom (i Z'))) ≫ catInfinity.homInclusion (W.obj Z) (W'.obj Z') ≫
        (ihom (L.obj (W.obj Z).1)).map (L.map (W'.ι Z')) =
      W.map Z Z' ≫ catInfinity.homInclusion (W.obj Z) (W.obj Z') ≫
        (ihom (L.obj (W.obj Z).1)).map (L.map (W.ι Z')) := by
    rw [← h₃]
    exact aux h₁
  have hr : (W'.map Z Z' ≫ eHomWhiskerRight SSet.{u + 1} (functorHom (i Z))
      (quasicategoryObj (W'.obj Z'))) ≫ catInfinity.homInclusion (W.obj Z) (W'.obj Z') ≫
        (ihom (L.obj (W.obj Z).1)).map (L.map (W'.ι Z')) =
      (W'.map Z Z' ≫ catInfinity.homInclusion (W'.obj Z) (W'.obj Z') ≫
        (ihom (L.obj (W'.obj Z).1)).map (L.map (W'.ι Z'))) ≫ (pre (L.map (i Z))).app _ := by
    refine (aux h₂).trans ?_
    rw [h₄]
    simp only [Category.assoc]
    rfl
  refine hl.trans (Eq.trans ?_ hr.symm)
  refine (W.map_comp_homInclusion Z Z').trans (Eq.trans ?_
    (congrArg (· ≫ (pre (L.map (i Z))).app _) (W'.map_comp_homInclusion Z Z')).symm)
  exact (congrArg (fun t ↦ L.map _ ≫ simplicialULiftExpComparison _ _ ≫ t) h₅.symm).trans
    (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm)

variable (hi' : ∀ Z, SSet.categoricalFibrations (i Z))

/-- The simplicial functor that sends a marked fibration to the inclusion of its subobjects. -/
@[expose]
def arrowFunctor : simplicialCategory T ⟶ FibrantArrow.category catInfinitySimplicial.{u} where
  obj Z := fibrantArrow (i Z) (hi' Z)
  map Z Z' := pullback.lift (W.map Z Z') (W'.map Z Z') (by
    exact map_eHomWhiskerLeft W W' i hi Z Z')
  map_id Z := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((W.eId_comp_map Z).trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((W'.eId_comp_map Z).trans (pullback.lift_snd _ _ _).symm))
  map_comp P Q R := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((W.eComp_comp_map P Q R).trans (comp_aux (pullback.lift_fst _ _ _)
          (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _)).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((W'.eComp_comp_map P Q R).trans (comp_aux (pullback.lift_snd _ _ _)
          (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)).symm))

end HigherAlgebra.MarkedOver.MarkedFibration.SubobjectFamily

end
