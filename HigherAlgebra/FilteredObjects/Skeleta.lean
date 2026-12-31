module

public import HigherAlgebra.FilteredObjects.SkeletalExtension
public import HigherToposTheory.Chapter4.FiniteColimits
import HigherAlgebra.Limits.RestrictionAlongInclusion
import HigherAlgebra.Nerve.Cones
import HigherAlgebra.Nerve.KanExtensionRestriction
import HigherToposTheory.Chapter1.FinitePosetAttachment
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Skeletal filtrations on all pairs

A skeletal functor on the pairs `(n, [m])` with `-1 ≤ m ≤ n` contains, for every `n`, only the part
of the `n`-skeleton in degrees `m ≤ n`. In this file we extend it to all pairs. A functor `G` on all
pairs is called a skeletal filtration (`IsSkeletalFiltration`) if it is a left Kan extension from
the pairs with `0 ≤ m ≤ n`, and if its restriction to these pairs is constant in `n`.

* The skeletal filtrations are the left Kan extensions of the skeletal functors on the pairs with
  `m ≤ n` (`isSkeletalFiltration_iff`).
* If `C` has finite colimits, then restriction to the pairs with `m ≤ n` is a trivial Kan fibration
  (`trivialKanFibrations_restrictSkeletalFiltration`). For `n < m` the value at `(n, [m])` is a
  colimit over the finite partially ordered set of the surjections `[m] → [b]` with `b ≤ n`, because
  every map `[m] → [l]` has a unique factorization into a surjection and an injection.
* The row `[m] ↦ G(n, [m])` is a left Kan extension from the ordinals `[m]` with `0 ≤ m ≤ N`, for
  every `N ≥ n` (`IsSkeletalFiltration.isPointwiseLeftKan_row`). So the rows `n` and `n + 1` can be
  compared as colimits over the same category.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Quasicategory
open HigherToposTheory.FiniteLimitColimit (restrictFunctors)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.FilteredObjects

/-! ### Quotients of a finite ordinal -/

/-- The surjections from `[m]` to an ordinal `[b]` with `b ≤ n`. -/
private structure Quotients (m n : ℕ) : Type where
  len : Fin (n + 1)
  map : ⦋m⦌ ⟶ ⦋(len : ℕ)⦌
  epi : Epi map

namespace Quotients

variable {m n : ℕ}

private instance : Finite (Quotients m n) := by
  have (b : Fin (n + 1)) : Finite (⦋m⦌ ⟶ ⦋(b : ℕ)⦌) :=
    Finite.of_injective (fun f ↦ (f.toOrderHom : Fin (m + 1) → Fin (b + 1))) fun f g h ↦
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ h)
  exact Finite.of_injective
    (fun x : Quotients m n ↦ (⟨x.len, x.map⟩ : Σ b : Fin (n + 1), (⦋m⦌ ⟶ ⦋(b : ℕ)⦌)))
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by cases h; rfl

private instance : PartialOrder (Quotients m n) where
  le x y := ∃ g : ⦋(y.len : ℕ)⦌ ⟶ ⦋(x.len : ℕ)⦌, y.map ≫ g = x.map
  le_refl x := ⟨𝟙 _, Category.comp_id _⟩
  le_trans x y z := by
    rintro ⟨g, hg⟩ ⟨g', hg'⟩
    exact ⟨g' ≫ g, by rw [← Category.assoc, hg', hg]⟩
  le_antisymm := by
    rintro ⟨b, σ, hσ⟩ ⟨b', σ', hσ'⟩ ⟨g, hg⟩ ⟨g', hg'⟩
    dsimp only at g g' hg hg'
    have h₁ : g' ≫ g = 𝟙 _ := by
      rw [← cancel_epi σ, ← Category.assoc, hg', hg, Category.comp_id]
    have h₂ : g ≫ g' = 𝟙 _ := by
      rw [← cancel_epi σ', ← Category.assoc, hg, hg', Category.comp_id]
    have : Mono g := mono_of_mono_fac h₂
    have : Mono g' := mono_of_mono_fac h₁
    obtain rfl : b = b' := Fin.ext
      (le_antisymm (SimplexCategory.len_le_of_mono g') (SimplexCategory.len_le_of_mono g))
    have : IsIso g := ⟨g', h₂, h₁⟩
    rw [SimplexCategory.eq_id_of_isIso g, Category.comp_id] at hg
    subst hg
    rfl

/-- The map of ordinals given by a relation between two quotients. -/
private noncomputable def hom {x y : Quotients m n} (f : x ⟶ y) :
    ⦋(y.len : ℕ)⦌ ⟶ ⦋(x.len : ℕ)⦌ := (leOfHom f).choose

private theorem map_hom {x y : Quotients m n} (f : x ⟶ y) : y.map ≫ hom f = x.map :=
  (leOfHom f).choose_spec

private theorem hom_eq {x y : Quotients m n} (f : x ⟶ y) {g} (h : y.map ≫ g = x.map) :
    hom f = g := by
  have := y.epi
  rw [← cancel_epi y.map, map_hom, h]

/-- Every map from `[m]` to `[b]` with `b ≤ n` is a quotient map followed by a map which is unique
and which factors through all other such factorizations. -/
private theorem exists_factorization {b : SimplexCategory} (hb : b.len ≤ n) (θ : ⦋m⦌ ⟶ b) :
    ∃ (x : Quotients m n) (g : ⦋(x.len : ℕ)⦌ ⟶ b), x.map ≫ g = θ ∧
      ∀ (y : Quotients m n) (g' : ⦋(y.len : ℕ)⦌ ⟶ b), y.map ≫ g' = θ →
        ∃ f : x ⟶ y, hom f ≫ g = g' := by
  let F := Limits.Image.monoFactorisation θ
  have hF : F.e ≫ F.m = θ := F.fac
  have he : Epi F.e := inferInstanceAs (Epi (Limits.factorThruImage θ))
  have hm : Mono F.m := F.m_mono
  refine ⟨⟨⟨F.I.len, Nat.lt_succ_of_le ((SimplexCategory.len_le_of_mono F.m).trans hb)⟩, F.e, he⟩,
    F.m, hF, fun y g' hg' ↦ ?_⟩
  have := y.epi
  have : IsSplitEpi y.map := isSplitEpi_of_epi _
  have hs : StrongEpi y.map := inferInstance
  have sq : CommSq F.e y.map F.m g' := ⟨hF.trans hg'.symm⟩
  have : sq.HasLift := (hs.llp F.m).sq_hasLift sq
  refine ⟨homOfLE ⟨sq.lift, sq.fac_left⟩, ?_⟩
  rw [hom_eq _ sq.fac_left]
  exact sq.fac_right

private theorem finite_nerve : (nerve (AsSmall.{u} (Quotients m n))).Finite := by
  have : (nerve (ULift.{u} (Quotients m n))).Finite := FinitePosetAttachment.nerveFin
  let G : ULift.{u} (Quotients m n) ⥤ AsSmall.{u} (Quotients m n) :=
    { obj x := AsSmall.up.obj x.down
      map {x y} f := AsSmall.up.map (homOfLE (show x.down ≤ y.down from (leOfHom f : x ≤ y))) }
  have : G.Full := ⟨fun {x y} f ↦
    ⟨homOfLE (show x.down ≤ y.down from leOfHom (show x.down ⟶ y.down from ULift.down f)), rfl⟩⟩
  have : G.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  have : IsIso (nerveMap G) := isIso_nerveMap G ⟨fun x y h ↦
    congrArg (fun z : AsSmall.{u} (Quotients m n) ↦ (⟨AsSmall.down.obj z⟩ : ULift.{u} _)) h,
    fun x ↦ ⟨⟨ULift.down x⟩, rfl⟩⟩
  exact SSet.finite_of_iso (asIso (nerveMap G))

end Quotients

/-! ### Pairs -/

/-- The pairs `(n, [m])` with `0 ≤ m ≤ n`. -/
abbrev simplicialPairs : ObjectProperty AugmentedPairs := fun a ↦ 0 ≤ a.degree ∧ a.degree ≤ a.1

variable {C : SSet.{u}} [C.Quasicategory]

/-- A functor `G` on all pairs `(n, [m])` is a skeletal filtration if it is a left Kan extension
from the pairs with `0 ≤ m ≤ n`, and if its restriction to these pairs is constant in the first
direction. Then `G(n, -)` is the `n`-skeleton of a simplicial object with its augmentation to the
colimit. -/
structure IsSkeletalFiltration (G : smallNerve.{u} AugmentedPairs ⟶ C) : Prop where
  /-- The functor is a left Kan extension from the pairs with `0 ≤ m ≤ n`. -/
  isPointwiseLeftKan : IsPointwiseLeftKan (smallProperty simplicialPairs) G
  /-- The maps `G(n, [k]) ⟶ G(n', [k])` with `0 ≤ k ≤ n` are isomorphisms in the homotopy
  category. -/
  isConstant : IsConstant (smallNerveMap nonemptyInclusion ≫ smallNerveMap skeletalPairs.ι ≫ G)

/-- The arrow from a quotient `[b]` of `[m]` with `b ≤ n`. -/
private noncomputable def quotientArrows (m n : ℕ) : AsSmall.{u} (Quotients m n) ⥤
    CostructuredArrow (smallFunctor.{u} skeletalPairs.ι)
      (AsSmall.up.obj ((n, op (.of ⦋m⦌)) : AugmentedPairs)) where
  obj x := .mk (Y := AsSmall.up.obj (⟨(n, op (.of ⦋((ULift.down x).len : ℕ)⦌)),
      Int.ofNat_le.2 (Nat.lt_succ_iff.1 (ULift.down x).len.2)⟩ : skeletalPairs.FullSubcategory))
    (AsSmall.up.map (𝟙 n, Quiver.Hom.op (WithInitial.incl.map (ULift.down x).map)))
  map f := CostructuredArrow.homMk
    (AsSmall.up.map (ObjectProperty.homMk (𝟙 n, Quiver.Hom.op (WithInitial.incl.map
      (Quotients.hom (ULift.down f))))))
    (ULift.ext (Prod.ext (Subsingleton.elim _ _) (Quiver.Hom.unop_inj
      ((WithInitial.incl.map_comp _ _).symm.trans
        (congrArg WithInitial.incl.map (Quotients.map_hom (ULift.down f)))))))
  map_id x := by
    refine CostructuredArrow.hom_ext _ _ (ULift.ext (ObjectProperty.hom_ext _ (Prod.ext rfl
      (Quiver.Hom.unop_inj ?_))))
    exact congrArg WithInitial.incl.map
      (Quotients.hom_eq (𝟙 (ULift.down x)) (Category.comp_id (ULift.down x).map))
  map_comp f g := by
    refine CostructuredArrow.hom_ext _ _ (ULift.ext (ObjectProperty.hom_ext _ (Prod.ext
      (Subsingleton.elim _ _) (Quiver.Hom.unop_inj ?_))))
    refine (congrArg WithInitial.incl.map (Quotients.hom_eq (ULift.down f ≫ ULift.down g)
      (g := Quotients.hom (ULift.down g) ≫ Quotients.hom (ULift.down f)) ?_)).trans
      (WithInitial.incl.map_comp _ _)
    rw [← Category.assoc, Quotients.map_hom, Quotients.map_hom]

private theorem hasInitialFactorizations_quotientArrows (m n : ℕ) :
    HasInitialFactorizations (smallProperty.{u} skeletalPairs) (quotientArrows m n) := by
  rintro ⟨⟨l, ⟨b⟩⟩⟩ hx f
  have hl : l ≤ n := leOfHom (ULift.down f).1
  cases b with
  | star => exact PEmpty.elim (ULift.down f).2.unop
  | of b =>
    have hb : b.len ≤ l := Int.ofNat_le.1 hx
    obtain ⟨x, g, hg, h⟩ := Quotients.exists_factorization (hb.trans hl)
      (WithInitial.down (ULift.down f).2.unop)
    refine ⟨AsSmall.up.obj x, AsSmall.up.map (homOfLE hl, Quiver.Hom.op (WithInitial.incl.map g)),
      ?_, fun y g' hg' ↦ ?_⟩
    · refine ULift.ext (Prod.ext (Subsingleton.elim _ _) (Quiver.Hom.unop_inj ?_))
      exact congrArg WithInitial.incl.map hg
    · obtain ⟨k, hk⟩ := h (ULift.down y) (WithInitial.down (ULift.down g').2.unop)
        (congrArg (fun z : AsSmall.up.obj ((l, op (.of b)) : AugmentedPairs) ⟶
          AsSmall.up.obj ((n, op (.of ⦋m⦌)) : AugmentedPairs) ↦
            WithInitial.down (ULift.down z).2.unop) hg')
      refine ⟨AsSmall.up.map k, ?_, fun _ _ ↦ ULift.ext (Subsingleton.elim _ _)⟩
      refine ULift.ext (Prod.ext (Subsingleton.elim _ _) (Quiver.Hom.unop_inj ?_))
      exact congrArg WithInitial.incl.map hk

/-! ### Extension to all pairs -/

private theorem isFullInclusion_skeletalPairs :
    IsFullInclusion (smallFunctor.{u} skeletalPairs.ι) (smallProperty skeletalPairs) :=
  isFullInclusion_smallFunctor (fun _ _ h ↦ ObjectProperty.FullSubcategory.ext h)
    fun d ↦ ⟨fun hd ↦ ⟨⟨d, hd⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.property⟩

private theorem isColimitDiagram_restrict_iff (G : smallNerve.{u} AugmentedPairs ⟶ C)
    (d : AsSmall.{u} skeletalPairs.FullSubcategory) :
    IsColimitDiagram (inducedCommaCone (smallProperty fun a ↦ 0 ≤ a.obj.degree)
        (smallNerveMap skeletalPairs.ι ≫ G) (nerveVertex d)) ↔
      IsColimitDiagram (inducedCommaCone (smallProperty simplicialPairs) G
        (nerveVertex ((smallFunctor skeletalPairs.ι).obj d))) := by
  have := (isFullInclusion_skeletalPairs.{u}).full
  have := (isFullInclusion_skeletalPairs.{u}).faithful
  exact isColimitDiagram_inducedCommaCone_comp_iff_of_full
    (fun z hz ↦ ⟨hz, (ULift.down z).property⟩)
    (fun y hy _ ↦ ⟨AsSmall.up.obj ⟨ULift.down y, hy.2⟩, hy.1, rfl⟩) G

/-- A functor on all pairs is a skeletal filtration if and only if it is a left Kan extension from
the pairs `(n, [m])` with `m ≤ n` and its restriction to these pairs is skeletal. -/
theorem isSkeletalFiltration_iff (G : smallNerve.{u} AugmentedPairs ⟶ C) :
    IsSkeletalFiltration G ↔ IsPointwiseLeftKan (smallProperty skeletalPairs) G ∧
      IsSkeletal (smallNerveMap skeletalPairs.ι ≫ G) := by
  rw [isSkeletal_iff]
  have key : IsPointwiseLeftKan (smallProperty fun a ↦ 0 ≤ a.obj.degree)
      (smallNerveMap skeletalPairs.ι ≫ G) ↔ ∀ d, objectsOf (smallProperty skeletalPairs) d →
        IsColimitDiagram (inducedCommaCone (smallProperty simplicialPairs) G (nerveVertex d)) := by
    refine ⟨fun h d hd ↦ (isColimitDiagram_restrict_iff G ⟨⟨ULift.down d, hd⟩⟩).1 (h _), fun h ↦ ?_⟩
    refine (isPointwiseLeftKan_iff_forall _).2 fun d _ ↦ ?_
    exact (isColimitDiagram_restrict_iff G d).2 (h _ (ULift.down d).property)
  have hle : smallProperty.{u} simplicialPairs ≤ smallProperty skeletalPairs := fun _ h ↦ h.2
  constructor
  · intro h
    have h₁ := key.2 fun d _ ↦ h.isPointwiseLeftKan (nerveVertex d)
    exact ⟨(isPointwiseLeftKan_iff_of_le hle G (key.1 h₁)).2 h.isPointwiseLeftKan, h₁,
      h.isConstant⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨(isPointwiseLeftKan_iff_of_le hle G (key.1 h₂)).1 h₁, h₃⟩

omit [C.Quasicategory] in
private theorem hasColimitAt_skeletalPairs (hC : AdmitsFiniteColimits C)
    (F : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C) (d : AsSmall.{u} AugmentedPairs)
    (hd : ¬ objectsOf (smallProperty skeletalPairs) d) :
    HasColimitAt (smallFunctor.{u} skeletalPairs.ι) d (smallProperty skeletalPairs) F := by
  obtain ⟨⟨n, ⟨a⟩⟩⟩ := d
  cases a with
  | star => exact absurd (show (-1 : ℤ) ≤ n by lia) hd
  | of a =>
    obtain ⟨m⟩ := a
    have := Quotients.finite_nerve.{u} (m := m) (n := n)
    obtain ⟨q, hq, hc⟩ := hC _ (nerveMap (quotientArrows m n ⋙ CostructuredArrow.proj _ _) ≫ F)
    exact ⟨_, _, _, hasInitialFactorizations_quotientArrows m n, q, hq, hc⟩

/-- Restriction from the skeletal filtrations to the skeletal functors on the pairs `(n, [m])` with
`m ≤ n`. -/
noncomputable abbrev restrictSkeletalFiltration (C : SSet.{u}) [C.Quasicategory] :=
  restrictFunctors (E := C) (P := IsSkeletalFiltration) (Q := IsSkeletal)
    (smallNerveMap.{u} skeletalPairs.ι) fun G hG ↦ ((isSkeletalFiltration_iff G).1 hG).2

/-- If `C` has finite colimits, then restriction from the skeletal filtrations to the skeletal
functors is a trivial Kan fibration. -/
theorem trivialKanFibrations_restrictSkeletalFiltration (hC : AdmitsFiniteColimits C) :
    trivialKanFibrations (restrictSkeletalFiltration C) :=
  isFullInclusion_skeletalPairs.trivialKanFibrations_restrictFunctors isSkeletalFiltration_iff
    fun F _ ↦ hasColimitAt_skeletalPairs hC F

/-! ### Rows -/

/-- The functor `[m] ↦ (n, [m])`. -/
@[expose] def pairsRow (n : ℕ) : AugmentedSimplexCategoryᵒᵖ ⥤ AugmentedPairs :=
  Functor.prod' ((Functor.const _).obj n) (𝟭 _)

/-- Let `P` be a property of finite ordinals that is satisfied by `[m]` for `0 ≤ m ≤ n`. Then the
row `n` of a skeletal filtration is a left Kan extension from the ordinals with the
property `P`. -/
theorem IsSkeletalFiltration.isPointwiseLeftKan_row {G : smallNerve.{u} AugmentedPairs ⟶ C}
    (hG : IsSkeletalFiltration G) (n : ℕ) {P : ObjectProperty AugmentedSimplexCategoryᵒᵖ}
    (hP : ∀ a, 0 ≤ augmentedSimplexDegree a.unop → augmentedSimplexDegree a.unop ≤ n → P a) :
    IsPointwiseLeftKan (smallProperty P) (smallNerveMap (pairsRow n) ≫ G) := by
  let P₀ : ObjectProperty AugmentedSimplexCategoryᵒᵖ := fun a ↦
    0 ≤ augmentedSimplexDegree a.unop ∧ augmentedSimplexDegree a.unop ≤ n
  have key (e : AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) : IsColimitDiagram (inducedCommaCone
      (smallProperty P₀) (smallNerveMap (pairsRow n) ≫ G) (nerveVertex e)) := by
    refine (isColimitDiagram_inducedCommaCone_comp_iff (P := smallProperty simplicialPairs)
      (fun _ hz ↦ hz) ?_ G).2 (hG.isPointwiseLeftKan _)
    rintro ⟨⟨l, b⟩⟩ ⟨h₀, h⟩ ⟨f, g⟩
    have hl : l ≤ n := leOfHom f
    refine ⟨AsSmall.up.obj b, ⟨h₀, h.trans (Int.ofNat_le.2 hl)⟩, AsSmall.up.map (homOfLE hl, 𝟙 b),
      AsSmall.up.map g, ULift.ext (Prod.ext (Subsingleton.elim _ _) (Category.id_comp _)),
      fun z' _ g' k' h' ↦ ?_⟩
    refine ⟨AsSmall.up.map (ULift.down g').2, ⟨ULift.ext (Prod.ext (Subsingleton.elim _ _)
      (Category.id_comp _)), ULift.ext (congrArg (fun x ↦ (ULift.down x).2) h')⟩,
      fun l hl ↦ ULift.ext ?_⟩
    exact (Category.id_comp _).symm.trans (congrArg (fun x ↦ (ULift.down x).2) hl.1)
  have h₀ : IsPointwiseLeftKan (smallProperty P₀) (smallNerveMap (pairsRow n) ≫ G) :=
    (isPointwiseLeftKan_iff_forall _).2 fun d _ ↦ key d
  exact (isPointwiseLeftKan_iff_of_le (fun _ h ↦ hP _ h.1 h.2) _ fun d _ ↦ key d).2 h₀

end HigherAlgebra.FilteredObjects
