module

public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
public import HigherAlgebra.Nerve.HomotopyDiagram
public import HigherToposTheory.Chapter4.CofinalComposition
public import HigherToposTheory.Chapter4.CofinalUndercategories
public import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
public import HigherToposTheory.Chapter4.WeaklyContractibleColimits
public import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
public import LeanFormalizations.Quasicategories.NerveJoin

/-!
# Cones given by functors to categories of arrows

Let `j : A ⥤ D` be a functor of ordinary categories and let `d` be an object of `D`. A functor `L`
from `T` to the category of the arrows `j a ⟶ d` gives a cone `costructuredCone L` on the nerve of
`T` in the nerve of `D`, with the cone point `d`.

For a property `P` of the vertices of the nerve of `D`, the condition of a left Kan extension at `d`
is a statement on the cone over the comma simplicial set of `d`. We identify this simplicial set
with the nerve of the category of the arrows from objects of `P` to `d`. It follows that the cone of
`L` can be used in its place if every arrow from an object of `P` to `d` has a first factorization
through the arrows given by `L` (`isColimitDiagram_inducedCommaCone_iff`).

If the nerve of `T` is weakly contractible and a diagram sends the base of the cone to
isomorphisms, then the cone goes to a colimit cone exactly when the diagram sends the arrows to `d`
to isomorphisms (`isColimitDiagram_costructuredCone_comp_iff`).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (nerveJoinIso_inl nerveJoinIso_inr nerveJoinIso_naturality)
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Nerve

private abbrev Pt : Type u := Discrete PUnit.{u + 1}
private abbrev pt : Pt.{u} := ⟨PUnit.unit⟩

variable {T T' A D E : Type u} [SmallCategory T] [SmallCategory T'] [SmallCategory A]
  [SmallCategory D] [SmallCategory E] {j : A ⥤ D} {d : D}

/-! ### Cones on nerves -/

private theorem nerveMap_ext {F G : T ⥤ D} (h : nerveMap F = nerveMap G) : F = G :=
  congrArg Cat.Hom.toFunctor (nerveFunctor.map_injective
    (show nerveFunctor.map (X := Cat.of T) (Y := Cat.of D) F.toCatHom =
      nerveFunctor.map (X := Cat.of T) (Y := Cat.of D) G.toCatHom from h))

private theorem isIso_joinMap {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') [IsIso f] [IsIso g] :
    IsIso (simplicialJoinBifunctor.map (f ×ₘ g)) := by
  have : IsIso (f ×ₘ g) := (isIso_prod_iff ..).2 ⟨‹_›, ‹_›⟩
  infer_instance

private instance : IsIso (SSet.const (nerveVertex pt) : (Δ[0] : SSet.{u}) ⟶ nerve Pt.{u}) :=
  ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, by
    ext ⟨n⟩ x⟩

/-- The comparison of the right cone on a nerve with the nerve of a join. -/
private noncomputable def joinPt (T : Type u) [SmallCategory T] :
    simplicialJoin (nerve T) Δ[0] ⟶ nerve (Join T Pt.{u}) :=
  simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.const (nerveVertex pt)) ≫ (nerveJoinIso T Pt.{u}).inv

private instance : IsIso (joinPt T) := by
  have := isIso_joinMap (𝟙 (nerve T)) (SSet.const (nerveVertex pt) : Δ[0] ⟶ nerve Pt.{u})
  exact inferInstanceAs (IsIso (_ ≫ (nerveJoinIso T Pt.{u}).inv))

private theorem inl_joinPt :
    simplicialJoinInl (nerve T) Δ[0] ≫ joinPt T = nerveMap (Join.inclLeft _ _) := by
  rw [joinPt, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc, Category.id_comp]
  exact nerveJoinIso_inl _ _

private theorem inr_joinPt :
    simplicialJoinInr (nerve T) Δ[0] ≫ joinPt T = SSet.const (nerveVertex (Join.right pt)) := by
  rw [joinPt, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
  refine (congrArg (_ ≫ ·) (nerveJoinIso_inr _ _)).trans ((SSet.const_comp _ _).trans ?_)
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

private theorem map_joinPt (M : T' ⥤ T) :
    simplicialJoinBifunctor.map (nerveMap M ×ₘ 𝟙 Δ[0]) ≫ joinPt T =
      joinPt T' ≫ nerveMap (Join.mapPair M (𝟭 _)) := by
  have h : (nerveJoinIso T' Pt.{u}).inv ≫ nerveMap (Join.mapPair M (𝟭 _)) =
      simplicialJoinBifunctor.map (nerveMap M ×ₘ nerveMap (𝟭 Pt.{u})) ≫
        (nerveJoinIso T Pt.{u}).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact nerveJoinIso_naturality M (𝟭 _)
  rw [joinPt, joinPt, Category.assoc, h, ← Category.assoc, ← Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  rfl

private theorem joinPt_surjective (c : simplicialJoin (nerve T) Δ[0] ⟶ nerve D) :
    ∃ Φ : Join T Pt.{u} ⥤ D, joinPt T ≫ nerveMap Φ = c :=
  ⟨nerveFunctorPreimage (inv (joinPt T) ≫ c), by
    rw [nerveMap_nerveFunctorPreimage, IsIso.hom_inv_id_assoc]⟩

/-- A functor to the category of arrows `j a ⟶ d` as a functor on a join with a point. -/
private def joinFunctor (L : T ⥤ CostructuredArrow j d) : Join T Pt.{u} ⥤ D :=
  Join.mkFunctor (L ⋙ CostructuredArrow.proj j d ⋙ j) ((Functor.const _).obj d)
    { app p := (L.obj p.1).hom
      naturality := by
        rintro ⟨X, _⟩ ⟨Y, _⟩ ⟨g, _⟩
        change j.map (L.map g).left ≫ (L.obj Y).hom = (L.obj X).hom ≫ 𝟙 d
        rw [Category.comp_id, CostructuredArrow.w] }

/-- A functor `L` from `T` to the category of arrows `j a ⟶ d` gives a cone on the nerve of `T` with
the cone point `d`. The arrow from `t` to the cone point is `L t`. -/
noncomputable def costructuredCone (L : T ⥤ CostructuredArrow j d) :
    simplicialJoin (nerve T) Δ[0] ⟶ nerve D :=
  joinPt T ≫ nerveMap (joinFunctor L)

/-- The base of the cone of `L`. -/
theorem inl_costructuredCone (L : T ⥤ CostructuredArrow j d) :
    simplicialJoinInl _ _ ≫ costructuredCone L = nerveMap (L ⋙ CostructuredArrow.proj j d ⋙ j) := by
  rw [costructuredCone, ← Category.assoc, inl_joinPt]
  rfl

/-- The cone point of the cone of `L`. -/
theorem inr_costructuredCone (L : T ⥤ CostructuredArrow j d) :
    simplicialJoinInr _ _ ≫ costructuredCone L = SSet.const (nerveVertex d) := by
  rw [costructuredCone, ← Category.assoc, inr_joinPt, SSet.const_comp]
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

/-- The cone of `L` is natural in the target category. -/
theorem costructuredCone_comp_nerveMap (L : T ⥤ CostructuredArrow j d) (G : D ⥤ E) :
    costructuredCone L ≫ nerveMap G = costructuredCone (L ⋙ CostructuredArrow.post j G d) := by
  have h : joinFunctor L ⋙ G = joinFunctor (L ⋙ CostructuredArrow.post j G d) := by
    refine Functor.hext (by rintro (x | x) <;> rfl) ?_
    rintro (x | x) (y | y) f
    exacts [HEq.rfl, HEq.rfl, PEmpty.elim f, heq_of_eq (G.map_id d)]
  rw [costructuredCone, costructuredCone, Category.assoc, ← h]
  rfl

/-- The cone of `L` is natural in the index category. -/
theorem map_costructuredCone (M : T' ⥤ T) (L : T ⥤ CostructuredArrow j d) :
    simplicialJoinBifunctor.map (nerveMap M ×ₘ 𝟙 Δ[0]) ≫ costructuredCone L =
      costructuredCone (M ⋙ L) := by
  have h : Join.mapPair M (𝟭 _) ⋙ joinFunctor L = joinFunctor (M ⋙ L) := by
    refine Functor.hext (by rintro (x | x) <;> rfl) ?_
    rintro (x | x) (y | y) f
    exacts [HEq.rfl, HEq.rfl, PEmpty.elim f, HEq.rfl]
  rw [costructuredCone, ← Category.assoc, map_joinPt, Category.assoc, costructuredCone, ← h]
  rfl

private theorem joinFunctor_surjective (Y : T ⥤ A) (Φ : Join T Pt.{u} ⥤ D)
    (h : Join.inclLeft _ _ ⋙ Φ = Y ⋙ j) (h' : Φ.obj (Join.right pt) = d) :
    ∃ L : T ⥤ CostructuredArrow j d, L ⋙ CostructuredArrow.proj j d = Y ∧ joinFunctor L = Φ := by
  subst h'
  have ho (t : T) : j.obj (Y.obj t) = Φ.obj (Join.left t) := (Functor.congr_obj h t).symm
  have hf {s t : T} (f : s ⟶ t) : j.map (Y.map f) =
      eqToHom (ho s) ≫ Φ.map ((Join.inclLeft T Pt.{u}).map f) ≫ eqToHom (ho t).symm :=
    Functor.congr_hom h.symm f
  let L : T ⥤ CostructuredArrow j (Φ.obj (Join.right pt)) :=
    { obj t := .mk (Y := Y.obj t) (eqToHom (ho t) ≫ Φ.map (Join.edge t pt))
      map {s t} f := CostructuredArrow.homMk (Y.map f) (by
        have e : Φ.map ((Join.inclLeft T Pt.{u}).map f) ≫ Φ.map (Join.edge t pt) =
            Φ.map (Join.edge s pt) := (Φ.map_comp _ _).symm
        change j.map (Y.map f) ≫ eqToHom (ho t) ≫ Φ.map (Join.edge t pt) =
          eqToHom (ho s) ≫ Φ.map (Join.edge s pt)
        rw [hf f, ← e]
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
        exact (eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)) }
  refine ⟨L, rfl, Functor.hext ?_ ?_⟩
  · rintro (x | ⟨⟨⟩⟩)
    exacts [ho x, rfl]
  · rintro (x | ⟨⟨⟩⟩) (y | ⟨⟨⟩⟩) f
    exacts [(Functor.hcongr_hom h f.down).symm, eqToHom_comp_heq _ _, PEmpty.elim f,
      heq_of_eq (Φ.map_id (Join.right pt)).symm]

private theorem joinFunctor_injective (L L' : T ⥤ CostructuredArrow j d)
    (h : L ⋙ CostructuredArrow.proj j d = L' ⋙ CostructuredArrow.proj j d)
    (h' : joinFunctor L = joinFunctor L') : L = L' := by
  have key (x y : CostructuredArrow j d) (h : x.left = y.left) (h' : HEq x.hom y.hom) : x = y := by
    obtain ⟨x, ⟨⟨⟩⟩, f⟩ := x
    obtain ⟨y, ⟨⟨⟩⟩, g⟩ := y
    obtain rfl : x = y := h
    obtain rfl := eq_of_heq h'
    rfl
  have ho (t : T) : L.obj t = L'.obj t := key _ _ (Functor.congr_obj h t)
    (Functor.hcongr_hom h' (Join.edge t pt : (Join.left t : Join T Pt.{u}) ⟶ Join.right pt))
  refine CategoryTheory.Functor.ext ho fun s t f ↦ CostructuredArrow.hom_ext _ _ ?_
  simpa using Functor.congr_hom h f

/-! ### Comparison with the comma simplicial set -/

section Link

variable {P : ObjectProperty (nerve D).HomotopyCategory}

variable (P) in
/-- The objects of `D` whose vertices in the nerve have the property `P`. -/
abbrev objectsOf : ObjectProperty D := fun d ↦ P (SSet.HomotopyCategory.mk (nerveVertex d))

variable (P) in
/-- The nerve of the full subcategory of the objects with the property `P` maps to the full
simplicial subset of the vertices with the property `P`. -/
noncomputable def nerveToFullSubcategory :
    nerve (objectsOf P).FullSubcategory ⟶ (fullSubcategory (nerve D) P : SSet.{u}) :=
  SSet.Subcomplex.lift (nerveMap (objectsOf P).ι)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      have h : (nerveMap (objectsOf P).ι).app (op ⦋0⦌) x = nerveVertex (x.obj 0).obj :=
        ComposableArrows.ext₀ rfl
      rw [h]
      exact (x.obj 0).property)

/-- The map `nerveToFullSubcategory` followed by the inclusion is the nerve of the inclusion of the
full subcategory. -/
theorem nerveToFullSubcategory_ι :
    nerveToFullSubcategory P ≫ (fullSubcategory (nerve D) P).ι = nerveMap (objectsOf P).ι :=
  SSet.Subcomplex.lift_ι _ _

/-- The nerve of a full subcategory is a full simplicial subset of the nerve. -/
instance : IsIso (nerveToFullSubcategory P) := by
  have h (n) : IsIso ((nerveToFullSubcategory P).app n) := by
    refine (isIso_iff_bijective _).2 ⟨fun G G' h ↦ ?_, fun x ↦ ?_⟩
    · have key {K K' : Fin (n.unop.len + 1) ⥤ D} (hK : ∀ i, objectsOf P (K.obj i))
          (hK' : ∀ i, objectsOf P (K'.obj i)) (e : K = K') :
          (objectsOf P).lift K hK = (objectsOf P).lift K' hK' := by
        subst e
        rfl
      exact key (fun i ↦ (G.obj i).property) (fun i ↦ (G'.obj i).property)
        (congrArg Subtype.val h)
    · refine ⟨(objectsOf P).lift x.val fun i ↦ ?_, Subtype.ext rfl⟩
      have h := (mem_fullSubcategory_obj _ _).1 x.property (SimplexCategory.const _ _ i)
      have e : (nerve D).map (SimplexCategory.const ⦋0⦌ _ i).op x.val =
          nerveVertex ((show ComposableArrows D n.unop.len from x.val).obj i) :=
        ComposableArrows.ext₀ rfl
      rwa [e] at h
  exact NatIso.isIso_of_isIso_app _

private noncomputable def toLink (L : T ⥤ CostructuredArrow (objectsOf P).ι d) :
    nerve T ⟶ commaLink P (nerveVertex d) :=
  pullback.lift ((simplicialOvercategoryHomEquiv _ _).symm ⟨costructuredCone L,
      (inr_costructuredCone L).trans (SSet.yonedaEquiv_symm_zero _).symm⟩)
    (nerveMap (L ⋙ CostructuredArrow.proj _ _) ≫ nerveToFullSubcategory P) (by
      rw [Category.assoc, nerveToFullSubcategory_ι]
      refine (simplicialOvercategoryProjection_homEquiv _ _).trans ?_
      rw [Equiv.apply_symm_apply]
      exact inl_costructuredCone _)

private theorem toLink_evaluation (L : T ⥤ CostructuredArrow (objectsOf P).ι d) :
    simplicialJoinBifunctor.map (toLink L ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      linkEvaluation (fullSubcategory (nerve D) P).ι _ = costructuredCone L := by
  rw [linkEvaluation_on_probe, toLink, pullback.lift_fst, Equiv.apply_symm_apply]

private theorem toLink_projection (L : T ⥤ CostructuredArrow (objectsOf P).ι d) :
    toLink L ≫ linkProjection (fullSubcategory (nerve D) P).ι _ =
      nerveMap (L ⋙ CostructuredArrow.proj _ _) ≫ nerveToFullSubcategory P :=
  pullback.lift_snd _ _ _

private theorem link_ext {K : SSet.{u}} {f g : K ⟶ commaLink P (nerveVertex d)}
    (h : simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        linkEvaluation (fullSubcategory (nerve D) P).ι _ =
      simplicialJoinBifunctor.map (g ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        linkEvaluation (fullSubcategory (nerve D) P).ι _)
    (h' : f ≫ linkProjection (fullSubcategory (nerve D) P).ι _ =
      g ≫ linkProjection (fullSubcategory (nerve D) P).ι _) : f = g := by
  refine pullback.hom_ext ((simplicialOvercategoryHomEquiv _ _).injective (Subtype.ext ?_)) h'
  rw [← linkEvaluation_on_probe, ← linkEvaluation_on_probe, h]

private theorem nerveMap_toLink (M : T' ⥤ T) (L : T ⥤ CostructuredArrow (objectsOf P).ι d) :
    nerveMap M ≫ toLink L = toLink (M ⋙ L) := by
  refine link_ext ?_ ?_
  · rw [toLink_evaluation, ← map_costructuredCone, ← toLink_evaluation L, ← Category.assoc,
      ← Functor.map_comp]
    congr 2
  · rw [Category.assoc, toLink_projection, toLink_projection]
    rfl

private theorem toLink_surjective (z : nerve T ⟶ commaLink P (nerveVertex d)) :
    ∃ L, toLink L = z := by
  let i := (fullSubcategory (nerve D) P).ι
  let y := z ≫ linkProjection i _
  let Y := nerveFunctorPreimage (y ≫ inv (nerveToFullSubcategory P))
  have hY : nerveMap Y ≫ nerveToFullSubcategory P = y := by
    rw [nerveMap_nerveFunctorPreimage, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨Φ, hΦ⟩ := joinPt_surjective
    (simplicialJoinBifunctor.map (z ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ linkEvaluation i _)
  have h : Join.inclLeft _ _ ⋙ Φ = Y ⋙ (objectsOf P).ι := by
    refine nerveMap_ext ?_
    change nerveMap (Join.inclLeft _ _) ≫ nerveMap Φ = nerveMap Y ≫ nerveMap (objectsOf P).ι
    rw [← inl_joinPt, Category.assoc, hΦ, ← Category.assoc, simplicialJoinInl_naturality,
      Category.assoc, linkEvaluation_inl, ← nerveToFullSubcategory_ι]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ i) hY.symm).trans (Category.assoc _ _ _))
  have h' : Φ.obj (Join.right pt) = d := by
    have h := congrArg (· ≫ nerveMap Φ) (inr_joinPt (T := T))
    rw [Category.assoc, hΦ, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      linkEvaluation_inr, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h'
    exact (congrArg (fun x : ComposableArrows D 0 ↦ x.obj 0) h').symm
  obtain ⟨L, hL, hL'⟩ := joinFunctor_surjective Y Φ h h'
  refine ⟨L, link_ext ?_ ?_⟩
  · rw [toLink_evaluation, costructuredCone, hL', hΦ]
  · rw [toLink_projection, hL, hY]

private theorem toLink_injective {L L' : T ⥤ CostructuredArrow (objectsOf P).ι d}
    (h : toLink L = toLink L') : L = L' := by
  refine joinFunctor_injective _ _ (nerveMap_ext
    ((cancel_mono (nerveToFullSubcategory P)).1 ?_)) (nerveMap_ext ((cancel_epi (joinPt T)).1 ?_))
  · rw [← toLink_projection, ← toLink_projection, h]
  · exact (toLink_evaluation L).symm.trans (h ▸ toLink_evaluation L')

private instance : IsIso (toLink (𝟭 (CostructuredArrow (objectsOf P).ι d))) := by
  have key (T : Type u) [SmallCategory T] : Function.Bijective
      (fun w : nerve T ⟶ nerve (CostructuredArrow (objectsOf P).ι d) ↦ w ≫ toLink (𝟭 _)) := by
    have e (w : nerve T ⟶ nerve (CostructuredArrow (objectsOf P).ι d)) :
        w ≫ toLink (𝟭 _) = toLink (nerveFunctorPreimage w) := by
      conv_lhs => rw [← nerveMap_nerveFunctorPreimage w, nerveMap_toLink]
      rfl
    refine ⟨fun w w' h ↦ ?_, fun z ↦ ?_⟩
    · dsimp only at h
      rw [e, e] at h
      rw [← nerveMap_nerveFunctorPreimage w, toLink_injective h, nerveMap_nerveFunctorPreimage]
    · obtain ⟨L, rfl⟩ := toLink_surjective z
      exact ⟨nerveMap L, nerveMap_toLink L (𝟭 _)⟩
  refine isIso_of_bijective_comp _ fun n ↦ ?_
  let e := SSet.stdSimplex.isoNerve.{u} n
  have hb := key (ULift.{u} (Fin (n + 1)))
  refine ⟨fun w w' h ↦ (cancel_epi e.inv).1 (hb.1 ?_), fun z ↦ ?_⟩
  · dsimp only at h ⊢
    rw [Category.assoc, h, Category.assoc]
  · obtain ⟨w, hw⟩ := hb.2 (e.inv ≫ z)
    refine ⟨e.hom ≫ w, ?_⟩
    dsimp only at hw ⊢
    rw [Category.assoc, hw, Iso.hom_inv_id_assoc]

private theorem isCofinal_toLink {L : T ⥤ CostructuredArrow (objectsOf P).ι d}
    (h : IsCofinal (nerveMap L)) : IsCofinal (toLink L) := by
  have e : toLink L = nerveMap L ≫ toLink (𝟭 _) := (nerveMap_toLink L (𝟭 _)).symm
  rw [e]
  exact h.comp (isCofinal_of_isIso _)

private def liftArrow (hj : ∀ a, objectsOf P (j.obj a)) :
    CostructuredArrow j d ⥤ CostructuredArrow (objectsOf P).ι d where
  obj X := .mk (S := (objectsOf P).ι) (Y := (⟨j.obj X.left, hj _⟩ : (objectsOf P).FullSubcategory))
    (show (objectsOf P).ι.obj ⟨j.obj X.left, hj _⟩ ⟶ d from X.hom)
  map f := CostructuredArrow.homMk (ObjectProperty.homMk (j.map f.left)) (CostructuredArrow.w f)
  map_id _ := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (j.map_id _))
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (j.map_comp _ _))

private theorem costructuredCone_liftArrow (hj : ∀ a, objectsOf P (j.obj a))
    (L : T ⥤ CostructuredArrow j d) :
    costructuredCone (L ⋙ liftArrow hj) = costructuredCone L := by
  have h : joinFunctor (L ⋙ liftArrow hj) = joinFunctor L := by
    refine Functor.hext (by rintro (x | x) <;> rfl) ?_
    rintro (x | x) (y | y) f
    exacts [HEq.rfl, HEq.rfl, PEmpty.elim f, HEq.rfl]
  rw [costructuredCone, h]
  rfl

variable (P) in
/-- Let `L` be a functor from `T` to the category of arrows `j a ⟶ d`. The condition says that each
arrow `x ⟶ d` from an object with the property `P` factors through one of the arrows `L t`, and that
the category of these factorizations has an initial object. -/
@[expose] def HasInitialFactorizations (L : T ⥤ CostructuredArrow j d) : Prop :=
  ∀ (x : D) (_ : objectsOf P x) (f : x ⟶ d), ∃ (t : T) (g : x ⟶ j.obj (L.obj t).left),
    g ≫ (L.obj t).hom = f ∧ ∀ (t' : T) (g' : x ⟶ j.obj (L.obj t').left),
      g' ≫ (L.obj t').hom = f → ∃! k : t ⟶ t', g ≫ j.map (L.map k).left = g'

private theorem isCofinal_of_hasInitialFactorizations (hj : ∀ a, objectsOf P (j.obj a))
    {L : T ⥤ CostructuredArrow j d} (hL : HasInitialFactorizations P L) :
    IsCofinal (nerveMap (L ⋙ liftArrow hj)) := by
  refine (isCofinal_nerveMap_iff _).2 fun X ↦ ?_
  obtain ⟨⟨x, hx⟩, ⟨⟨⟩⟩, f⟩ := X
  obtain ⟨t, g, hg, hu⟩ := hL x hx f
  have key (Y : StructuredArrow (⟨⟨x, hx⟩, ⟨⟨⟩⟩, f⟩ : CostructuredArrow (objectsOf P).ι d)
      (L ⋙ liftArrow hj)) := hu Y.right Y.hom.left.hom (CostructuredArrow.w Y.hom)
  refine isWeaklyContractible_nerve_of_isInitial
    (c := StructuredArrow.mk (Y := t) (CostructuredArrow.homMk (ObjectProperty.homMk g) hg))
    (IsInitial.ofUniqueHom (fun Y ↦ StructuredArrow.homMk (key Y).exists.choose
      (CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (key Y).exists.choose_spec)))
      fun Y m ↦ StructuredArrow.hom_ext _ _ ((key Y).unique ?_ (key Y).exists.choose_spec))
  exact congrArg (fun z ↦ z.left.hom) (StructuredArrow.w m)

variable {C : SSet.{u}} [C.Quasicategory]

/-- The cone of a diagram over the comma simplicial set of `d` is a colimit cone exactly when the
cone given by a functor `L` with initial factorizations is a colimit cone. -/
theorem isColimitDiagram_inducedCommaCone_iff (hj : ∀ a, objectsOf P (j.obj a))
    {L : T ⥤ CostructuredArrow j d} (hL : HasInitialFactorizations P L) (F : nerve D ⟶ C) :
    IsColimitDiagram (inducedCommaCone P F (nerveVertex d)) ↔
      IsColimitDiagram (costructuredCone L ≫ F) := by
  rw [← costructuredCone_liftArrow hj, ← toLink_evaluation, Category.assoc]
  exact isColimitDiagram_restrict_iff
    (isCofinal_toLink (isCofinal_of_hasInitialFactorizations hj hL)) _

/-- A diagram on the comma simplicial set of `d` has a colimit if its restriction along a functor
`L` with initial factorizations has one. -/
theorem exists_isColimitDiagram_commaLink (hj : ∀ a, objectsOf P (j.obj a))
    {L : T ⥤ CostructuredArrow j d} (hL : HasInitialFactorizations P L)
    (F : (fullSubcategory (nerve D) P : SSet.{u}) ⟶ C) {q : simplicialJoin (nerve T) Δ[0] ⟶ C}
    (hq : simplicialJoinInl _ _ ≫ q = nerveMap (L ⋙ CostructuredArrow.proj _ _ ⋙
      (objectsOf P).lift j hj) ≫ nerveToFullSubcategory P ≫ F)
    (hc : IsColimitDiagram q) :
    ∃ q : simplicialJoin (commaLink P (nerveVertex d)) Δ[0] ⟶ C,
      simplicialJoinInl _ _ ≫ q = linkProjection (fullSubcategory (nerve D) P).ι
        (SSet.yonedaEquiv.symm (nerveVertex d)) ≫ F ∧ IsColimitDiagram q := by
  refine exists_colimitDiagram_of_cofinal_restriction
    (isCofinal_toLink (isCofinal_of_hasInitialFactorizations hj hL)) _ (hq.trans ?_) hc
  rw [← Category.assoc, ← Category.assoc, toLink_projection]
  rfl

end Link

/-! ### Weakly contractible index categories -/

section Contractible

variable {C : SSet.{u}} [C.Quasicategory]

/-- Let the nerve of `T` be weakly contractible and let `F` send the arrows of the base of the cone
of `L` to isomorphisms. The image of the cone is a colimit cone exactly when `F` sends the arrows to
the cone point to isomorphisms. -/
theorem isColimitDiagram_costructuredCone_comp_iff (hT : IsWeaklyContractible (nerve T))
    (L : T ⥤ CostructuredArrow j d) (F : nerve D ⟶ C)
    (h : ∀ (a b : T) (f : a ⟶ b), IsIso ((homotopyCategoryFunctor F).map (j.map (L.map f).left))) :
    IsColimitDiagram (costructuredCone L ≫ F) ↔
      ∀ t, IsIso ((homotopyCategoryFunctor F).map (L.obj t).hom) := by
  rw [isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible_of_inl hT]
  · rw [costructuredCone, Category.assoc, forall_isIso_homMk_app_iff]
    refine ⟨fun h t ↦ (isIso_homotopyCategoryFunctor_nerveMap_comp_iff _ F _).1
      (h _ _ (Join.edge t pt)), fun h' a b f ↦
        (isIso_homotopyCategoryFunctor_nerveMap_comp_iff (joinFunctor L) F f).2 ?_⟩
    rcases a with a | ⟨⟨⟩⟩ <;> rcases b with b | ⟨⟨⟩⟩
    · exact h a b f.down
    · exact h' a
    · exact PEmpty.elim f
    · exact inferInstanceAs (IsIso ((homotopyCategoryFunctor F).map (𝟙 d)))
  · rw [← Category.assoc, inl_costructuredCone, ← Category.id_comp (nerveMap _ ≫ F),
      forall_isIso_homMk_app_iff]
    exact fun a b f ↦ (isIso_homotopyCategoryFunctor_nerveMap_comp_iff _ F f).2 (h a b f)

end Contractible

end HigherAlgebra.Nerve
