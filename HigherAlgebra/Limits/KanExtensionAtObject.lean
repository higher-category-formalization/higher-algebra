module

public import HigherAlgebra.Limits.ColimitConeAt
public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
public import HigherToposTheory.Chapter6.GroupoidObjects
import HigherAlgebra.Limits.ColimitCones
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Kan extensions at one object

Let `P` be a full subcategory of a quasicategory `B`, and let `F` be a functor on `B`. We describe
the Kan extension conditions in two cases where only one object of `B` is not in `P`.

* If this object is the cone point of `B`, then `F` is a left Kan extension of its restriction to
  `P` if and only if `F` is a colimit cone (`isPointwiseLeftKan_iff_isColimitConeAt`).
* If `B` is the nerve of a category `D`, then the right Kan extension condition at an object of `D`
  can be tested on a left cone over a smaller category `A`
  (`isLimitDiagram_inducedRightCommaCone_iff`). The functor from `A` to the category of all maps
  from the object to objects of `P` has to be cofinal, in the sense for limits.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory SSet
open HigherAlgebra.SimplicialSet
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Limits

/-! ### Left Kan extensions at a cone point -/

private theorem isPointwiseLeftKan_iso_comp_iff {A B C : SSet.{u}} [C.Quasicategory] (e : A ≅ B)
    (P : ObjectProperty B.HomotopyCategory) (F : B ⟶ C) :
    IsPointwiseLeftKan (P.inverseImage (mapHomotopyCategory e.hom)) (e.hom ≫ F) ↔
      IsPointwiseLeftKan P F := by
  have he : IsRightFibration e.hom :=
    (isRightFibration_iff_rightFibrations _).2 (MorphismProperty.of_isIso _ _)
  have h (x : A _⦋0⦌) : IsColimitDiagram (inducedCommaCone P F (e.hom.app (op ⦋0⦌) x)) ↔
      IsColimitDiagram (inducedCommaCone (P.inverseImage (mapHomotopyCategory e.hom))
        (e.hom ≫ F) x) := by
    rw [← commaProjection_inducedCone e.hom P F x]
    exact isColimitDiagram_restrict_iff
      (isCofinal_of_trivialKanFibrations (trivialKanFibrations_commaProjection e.hom he P x)) _
  refine ⟨fun H y ↦ ?_, fun H x ↦ (h x).1 (H _)⟩
  have hy : e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) y) = y := Iso.inv_hom_id_app_apply _ _ _
  rw [← hy]
  exact (h _).2 (H _)

/-- Let `v` be the cone point of `B`, and let `P` contain all other objects. A functor on `B` is a
left Kan extension of its restriction to `P` if and only if it is a colimit cone. -/
theorem isPointwiseLeftKan_iff_isColimitConeAt {B C : SSet.{u}} [B.Quasicategory] [C.Quasicategory]
    {v : (Δ[0] : SSet.{u}) ⟶ B} (hv : IsRightConePoint v) {P : ObjectProperty B.HomotopyCategory}
    (hP : ∀ x : B _⦋0⦌, P (HomotopyCategory.mk x) ↔ x ≠ yonedaEquiv v) (F : B ⟶ C) :
    IsPointwiseLeftKan P F ↔ IsColimitConeAt v F := by
  obtain ⟨e, ⟨h₁, h₂⟩, -⟩ := hv.existsUnique_iso
  have hK : (puncture v : SSet.{u}).Quasicategory := by
    unfold puncture
    infer_instance
  have hb : P.inverseImage (mapHomotopyCategory e.hom) = rightConeBaseObjects _ := by
    funext x
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    refine propext ((hP (e.hom.app _ x)).trans ?_)
    change _ ↔ x ∈ Set.range ((simplicialJoinInl (puncture v : SSet.{u}) Δ[0]).app (op ⦋0⦌))
    have hv' : yonedaEquiv v =
        e.hom.app _ (yonedaEquiv (simplicialJoinInr (puncture v : SSet.{u}) Δ[0])) :=
      (congrArg yonedaEquiv h₂).symm.trans (yonedaEquiv_comp _ _)
    have he : Function.Injective (e.hom.app (op ⦋0⦌)) :=
      ((isIso_iff_bijective _).1 (inferInstanceAs (IsIso (e.hom.app (op ⦋0⦌))))).1
    rw [hv', he.ne_iff]
    refine Iff.trans ?_ (mem_puncture_simplicialJoinInr_iff (puncture v : SSet.{u}) (n := 0) x)
    have hc (i : Fin 1) : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ := SimplexCategory.hom_zero_zero _
    simp [mem_puncture_iff, hc]
  rw [isColimitConeAt_iff h₂, ← isPointwiseLeftKan_iff_isColimitDiagram, ← hb,
    isPointwiseLeftKan_iso_comp_iff]

/-! ### Right Kan extensions at an object of a nerve -/

section Nerve

variable {A W D : Type u} [SmallCategory A] [SmallCategory W] [SmallCategory D]

/-- The objects of `D` that have the property `P`. -/
private abbrev objects (P : ObjectProperty (nerve D).HomotopyCategory) : ObjectProperty D :=
  fun d ↦ P (HomotopyCategory.mk (nerveVertex d))

private theorem exists_iso_fullSubcategory (P : ObjectProperty (nerve D).HomotopyCategory) :
    ∃ e : nerve (objects P).FullSubcategory ≅ (fullSubcategory (nerve D) P : SSet.{u}),
      e.hom ≫ (fullSubcategory (nerve D) P).ι = nerveMap (objects P).ι := by
  let f : nerve (objects P).FullSubcategory ⟶ (fullSubcategory (nerve D) P : SSet.{u}) :=
    Subcomplex.lift (nerveMap (objects P).ι) (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      have h : (nerveMap (objects P).ι).app (op ⦋0⦌) x = nerveVertex (x.obj 0).obj :=
        ComposableArrows.ext₀ rfl
      rw [h]
      exact (x.obj 0).property)
  have h (n) : IsIso (f.app n) := by
    refine (isIso_iff_bijective _).2 ⟨fun G G' h ↦ ?_, fun x ↦ ?_⟩
    · have key {K K' : Fin (n.unop.len + 1) ⥤ D} (hK : ∀ i, objects P (K.obj i))
          (hK' : ∀ i, objects P (K'.obj i)) (e : K = K') :
          (objects P).lift K hK = (objects P).lift K' hK' := by
        subst e
        rfl
      exact key (fun i ↦ (G.obj i).property) (fun i ↦ (G'.obj i).property)
        (congrArg Subtype.val h)
    · refine ⟨(objects P).lift x.val fun i ↦ ?_, Subtype.ext rfl⟩
      have h := (mem_fullSubcategory_obj _ _).1 x.property (SimplexCategory.const _ _ i)
      have e : (nerve D).map (SimplexCategory.const ⦋0⦌ _ i).op x.val =
          nerveVertex ((show ComposableArrows D n.unop.len from x.val).obj i) :=
        ComposableArrows.ext₀ rfl
      rwa [e] at h
  have : IsIso f := NatIso.isIso_of_isIso_app _
  exact ⟨asIso f, by rw [asIso_hom, Subcomplex.lift_ι]⟩

variable (J : W ⥤ D) {w : W} {i : A ⥤ W} (η : ∀ a, w ⟶ i.obj a) {Q : ObjectProperty D}
  (hQ : ∀ a, Q (J.obj (i.obj a)))

/-- The functor from `A` to the category of all maps from `J.obj w` to objects of `Q`. -/
private def toComma [Quiver.IsThin W] : A ⥤ StructuredArrow (J.obj w) Q.ι where
  obj a := StructuredArrow.mk (Y := (⟨J.obj (i.obj a), hQ a⟩ : Q.FullSubcategory)) (J.map (η a))
  map {a b} f := StructuredArrow.homMk (ObjectProperty.homMk (J.map (i.map f))) (by
    change J.map (η a) ≫ J.map (i.map f) = J.map (η b)
    rw [← J.map_comp]
    exact congrArg J.map (Subsingleton.elim _ _))
  map_id a := by
    apply StructuredArrow.ext
    apply ObjectProperty.hom_ext
    change J.map (i.map (𝟙 a)) = 𝟙 _
    simp
  map_comp f g := by
    apply StructuredArrow.ext
    apply ObjectProperty.hom_ext
    change J.map (i.map (f ≫ g)) = J.map (i.map f) ≫ J.map (i.map g)
    simp

/-- A chain in a category with at most one map between two objects is determined by its first object
and by the rest of the chain. -/
private theorem chain_eq [Quiver.IsThin W] {n : ℕ} (c : ComposableArrows W (n + 1))
    (s : ComposableArrows W n) (f : w ⟶ s.obj 0) (h₀ : c.obj 0 = w) (hs : c.δ₀ = s) :
    c = ComposableArrows.precomp s f :=
  ComposableArrows.ext_succ h₀ hs (Subsingleton.elim _ _)

private theorem homEquiv_toComma [Quiver.IsThin W]
    {h : simplicialJoin Δ[0] (nerve A) ⟶ nerve W}
    (h₁ : simplicialJoinInl _ _ ≫ h = SSet.const (nerveVertex w))
    (h₂ : simplicialJoinInr _ _ ≫ h = nerveMap i) :
    (simplicialUndercategoryHomEquiv (SSet.const (nerveVertex (J.obj w))) _
      (nerveMap (toComma J η hQ) ≫ nerveStructuredArrowToPullback Q.ι (J.obj w) ≫
        pullback.snd _ _)).val = h ≫ nerveMap J := by
  have h₃ : simplicialJoinInl _ _ ≫ h ≫ nerveMap J = SSet.const (nerveVertex (J.obj w)) := by
    rw [← Category.assoc, h₁, SSet.const_comp]
    exact congrArg _ (ComposableArrows.ext₀ rfl)
  suffices hm : nerveMap (toComma J η hQ) ≫ nerveStructuredArrowToPullback Q.ι (J.obj w) ≫
      pullback.snd _ _ = (simplicialUndercategoryHomEquiv _ _).symm ⟨h ≫ nerveMap J, h₃⟩ by
    rw [hm, Equiv.apply_symm_apply]
  ext n s
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n =>
  apply SSet.yonedaEquiv.symm.injective
  refine (SSet.yonedaEquiv_symm_comp _ _).symm.trans (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _))
  apply (nerveUndercategoryHomEquiv (J.obj w) n).injective
  apply Subtype.ext
  have e : SSet.yonedaEquiv.symm s ≫ nerveMap (toComma J η hQ) =
      SSet.yonedaEquiv.symm ((show ComposableArrows A n from s) ⋙ toComma J η hQ) :=
    SSet.yonedaEquiv_symm_comp _ _
  rw [← Category.assoc, e, nerveUndercategoryHomEquiv_nerveStructuredArrowToPullback_snd]
  change _ = joinPointChainEquiv n (simplicialUndercategoryHomEquiv _ _ (_ ≫ _)).val
  rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
  change _ = joinPointChainEquiv n (simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.yonedaEquiv.symm s) ≫
    h ≫ nerveMap J)
  rw [← Category.assoc, joinPointChainEquiv_comp, chain_eq (w := w) (joinPointChainEquiv n _)
    ((show ComposableArrows A n from s) ⋙ i) (η _) ?_ ?_]
  · exact ComposableArrows.ext_succ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  · rw [← joinPointChainEquiv_point, ← Category.assoc]
    refine (congrArg (· ≫ h) (simplicialJoinInl_naturality _ _)).trans ?_
    rw [Category.id_comp, h₁]
  · rw [← joinPointChainEquiv_base, ← Category.assoc]
    refine (congrArg (fun k ↦ SSet.yonedaEquiv (k ≫ h)) (simplicialJoinInr_naturality _ _)).trans ?_
    rw [Category.assoc, h₂, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    rfl

/-- The functor `toComma` is cofinal in the sense for limits if every map from `J.obj w` to an
object of `Q` has a last factorization through the maps `J.map (η a)`. -/
private theorem isCofinal_op_toComma [Quiver.IsThin A] [Quiver.IsThin W]
    (last : ∀ (d : D) (f : J.obj w ⟶ d), Q d → ∃ (a : A) (g : J.obj (i.obj a) ⟶ d),
      J.map (η a) ≫ g = f ∧ ∀ (b : A) (g' : J.obj (i.obj b) ⟶ d), J.map (η b) ≫ g' = f →
        ∃ m : b ⟶ a, J.map (i.map m) ≫ g = g') :
    IsCofinal (opFunctor.map (nerveMap (toComma J η hQ))) := by
  have h : IsCofinal (nerveMap (toComma J η hQ).op) := by
    refine (isCofinal_nerveMap_iff _).2 fun X ↦ ?_
    obtain ⟨X⟩ := X
    obtain ⟨a, g, hg, hlast⟩ := last X.right.obj X.hom X.right.property
    let c : StructuredArrow (op X) (toComma J η hQ).op :=
      StructuredArrow.mk (Y := op a) (StructuredArrow.homMk (ObjectProperty.homMk g) hg).op
    refine isWeaklyContractible_nerve_of_isInitial (c := c) (IsInitial.ofUniqueHom
      (fun Y ↦ ?_) fun Y m ↦ ?_)
    · have h := hlast Y.right.unop Y.hom.unop.right.hom (StructuredArrow.w Y.hom.unop)
      refine StructuredArrow.homMk h.choose.op (Quiver.Hom.unop_inj ?_)
      apply StructuredArrow.ext
      apply ObjectProperty.hom_ext
      exact h.choose_spec
    · apply StructuredArrow.ext
      exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  have e : opFunctor.map (nerveMap (toComma J η hQ)) =
      (nerveOpIso A).inv ≫ nerveMap (toComma J η hQ).op ≫ (nerveOpIso _).hom := by
    rw [nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
  rw [e]
  exact (isCofinal_of_isIso _).comp (h.comp (isCofinal_of_isIso _))

/-- Let `P` be a full subcategory of the nerve of a category `D`, and let `J : W ⥤ D` be a functor
on a preorder `W`. Let `w` be an object of `W` with maps `η a : w ⟶ i.obj a` to the values of a
functor `i : A ⥤ W`, and let `h` be the resulting left cone in `W`. Suppose that `J` sends the
objects `i.obj a` to objects of `P`, and that every map from `J.obj w` to an object of `P` has a
last factorization through the maps `J.map (η a)`. Then the right Kan extension condition for a
functor `F` at the object `J.obj w` says that `F` sends the left cone `h` to a limit diagram. -/
theorem isLimitDiagram_inducedRightCommaCone_iff [Quiver.IsThin A] [Quiver.IsThin W] {C : SSet.{u}}
    [C.Quasicategory] {P : ObjectProperty (nerve D).HomotopyCategory}
    (hP : ∀ a, P (HomotopyCategory.mk (nerveVertex (J.obj (i.obj a)))))
    (last : ∀ (d : D) (f : J.obj w ⟶ d), P (HomotopyCategory.mk (nerveVertex d)) →
      ∃ (a : A) (g : J.obj (i.obj a) ⟶ d), J.map (η a) ≫ g = f ∧
        ∀ (b : A) (g' : J.obj (i.obj b) ⟶ d), J.map (η b) ≫ g' = f →
          ∃ m : b ⟶ a, J.map (i.map m) ≫ g = g')
    {h : simplicialJoin Δ[0] (nerve A) ⟶ nerve W}
    (h₁ : simplicialJoinInl _ _ ≫ h = SSet.const (nerveVertex w))
    (h₂ : simplicialJoinInr _ _ ≫ h = nerveMap i) (F : nerve D ⟶ C) :
    IsLimitDiagram (inducedRightCommaCone P F (nerveVertex (J.obj w))) ↔
      IsLimitDiagram (h ≫ nerveMap J ≫ F) := by
  have key : ∀ σ : (Δ[0] : SSet.{u}) ⟶ nerve D, σ = SSet.const (nerveVertex (J.obj w)) →
      (IsLimitDiagram (coLinkEvaluation (fullSubcategory (nerve D) P).ι σ ≫ F) ↔
        IsLimitDiagram (h ≫ nerveMap J ≫ F)) := by
    rintro _ rfl
    obtain ⟨e, he⟩ := exists_iso_fullSubcategory P
    let L := toComma J η (Q := objects P) hP
    let M : pullback (nerveMap (objects P).ι) (simplicialUndercategoryProjection
        (SSet.const (nerveVertex (J.obj w)) : (Δ[0] : SSet.{u}) ⟶ nerve D)) ⟶
        relativeCoLink (fullSubcategory (nerve D) P).ι (SSet.const (nerveVertex (J.obj w))) :=
      (pullbackSymmetry _ _).hom ≫ pullback.map _ _ _ _ (𝟙 _) e.hom (𝟙 _)
        (by simp) (by rw [Category.comp_id, he])
    have hM : IsIso M := by
      dsimp only [M]
      infer_instance
    let m := nerveMap L ≫ nerveStructuredArrowToPullback (objects P).ι (J.obj w) ≫ M
    have hm : IsCofinal (opFunctor.map m) := by
      rw [CategoryTheory.Functor.map_comp]
      exact (isCofinal_op_toComma J η hP last).comp (isCofinal_of_isIso _)
    have hfst : m ≫ pullback.fst _ _ = nerveMap L ≫
        nerveStructuredArrowToPullback (objects P).ι (J.obj w) ≫ pullback.snd _ _ := by
      dsimp only [m, M]
      simp only [Category.assoc, pullback.map, pullback.lift_fst, Category.comp_id,
        pullbackSymmetry_hom_comp_fst]
    have hcone : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ m) ≫
        coLinkEvaluation (fullSubcategory (nerve D) P).ι (SSet.const (nerveVertex (J.obj w))) =
          h ≫ nerveMap J := by
      rw [coLinkEvaluation, ← simplicialUndercategoryHomEquiv_naturality, hfst]
      exact homEquiv_toComma J η hP h₁ h₂
    rw [← Category.assoc h, ← hcone, Category.assoc]
    exact isLimitDiagram_restrict_iff_of_op_cofinal hm _
  exact key _ (SSet.yonedaEquiv_symm_zero _)

end Nerve

end HigherAlgebra.Limits
