module

public import HigherAlgebra.FilteredObjects.SkeletalStages
public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.Limits.KanExtensionAtObject
import HigherAlgebra.Nerve.Cones
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.TruncatedKanExtension
import HigherToposTheory.Chapter1.FinitePosetAttachment

/-!
# From the half stage to the next stage

The stage `k + 1` of the category of the pairs `(n, [m])` contains one object more than the half
stage `k`, the pair `(k, [k])`. In a stable quasicategory a functor `F` on the stage `k + 1` is
skeletal if and only if its restriction to the half stage is skeletal and `F` is a right Kan
extension of this restriction (`isSkeletal_stage_succ_iff`). The reason is that a truncated
augmented simplicial object is a colimit at `[-1]` if and only if it is a limit at `[k]`.

The limit at `(k, [k])` may be taken over the proper faces of the `k`-simplex, with the empty face.
So it is a finite limit, and restriction of the skeletal functors from the stage `k + 1` to the half
stage `k` is a trivial Kan fibration (`trivialKanFibrations_restrictSkeletal_stage_succ`).
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Quasicategory
open HigherAlgebra.SimplexCategory HigherAlgebra.Stable
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.FilteredObjects

variable {k : ℕ}

/-- The stage `k + 1` contains the slice `k`. -/
theorem hasSlice_stage_succ (k : ℕ) : HasSlice (stage (k + 1)) k := fun _ ha ↦
  ⟨ha, fun _ ↦ k.lt_succ_self⟩

/-! ### Proper faces -/

private instance : Quiver.IsThin (AsSmall.{u} (Face k))ᵒᵖ := fun _ _ ↦ ⟨fun _ _ ↦
  Quiver.Hom.unop_inj (ULift.ext (Subsingleton.elim _ _))⟩

private abbrev isProper (k : ℕ) : ObjectProperty (AsSmall.{u} (Face k))ᵒᵖ :=
  fun x ↦ x ≠ op ⟨Face.whole k⟩

private instance : Quiver.IsThin (isProper.{u} k).FullSubcategory := fun _ _ ↦ ⟨fun _ _ ↦
  ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

private noncomputable def fromWhole (x : (AsSmall.{u} (Face k))ᵒᵖ) :
    (op ⟨Face.whole k⟩ : (AsSmall.{u} (Face k))ᵒᵖ) ⟶ x :=
  Quiver.Hom.op ⟨(Face.nonempty_hom_whole (ULift.down x.unop)).some⟩

private theorem degree_lt_of_isProper (a : (isProper.{u} k).FullSubcategory) :
    augmentedSimplexDegree ((Face.source k).obj (ULift.down a.obj.unop)) < k := by
  by_contra h
  exact a.property (Opposite.unop_injective (ULift.ext
    (Face.eq_whole_of_le_degree (not_lt.1 h))))

private instance : (nerve (isProper.{u} k).FullSubcategory).Finite := by
  let P : Type u := (ULift.{u} (Finset (Fin (k + 1))))ᵒᵈ
  let G : (isProper.{u} k).FullSubcategory ⥤ P :=
    { obj x := OrderDual.toDual ⟨Face.vertices (ULift.down x.obj.unop)⟩
      map h := homOfLE ((Face.nonempty_hom_iff _ _).1 ⟨h.hom.unop.down⟩)
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  have : (nerve P).Finite := FinitePosetAttachment.nerveFin
  have (n : SimplexCategoryᵒᵖ) : Mono ((nerveMap G).app n) := by
    refine (CategoryTheory.mono_iff_injective _).2 fun x y h ↦ ?_
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
    have h' : G.obj (x.obj i) = G.obj (y.obj i) :=
      congrArg (fun z : ComposableArrows P _ ↦ z.obj i) h
    exact ObjectProperty.FullSubcategory.ext (Opposite.unop_injective (ULift.ext
      (Face.vertices_injective (congrArg ULift.down (congrArg OrderDual.ofDual h')))))
  have : Mono (nerveMap G) := NatTrans.mono_of_mono_app _
  exact SSet.finite_of_mono (nerveMap G)

/-- The faces of the `k`-simplex in the slice `k`. -/
private abbrev faces (k : ℕ) :
    (AsSmall.{u} (Face k))ᵒᵖ ⥤ AsSmall.{u} (stage (k + 1)).FullSubcategory :=
  faceSource k ⋙ slice (hasSlice_stage_succ k)

private theorem halfStage_faces (a : (isProper.{u} k).FullSubcategory) :
    objectsOf (smallProperty fun a : (stage (k + 1)).FullSubcategory ↦ halfStage k a.obj)
      ((faces k).obj a.obj) :=
  ⟨degree_source_le _, fun _ ↦ .inr ⟨rfl, degree_lt_of_isProper a⟩⟩

/-- Every arrow from `(k, [k])` to an object of the half stage has a last factorization through a
proper face. -/
private theorem exists_last_face (d : AsSmall.{u} (stage (k + 1)).FullSubcategory)
    (f : (faces k).obj (op ⟨Face.whole k⟩) ⟶ d)
    (hd : objectsOf (smallProperty fun a : (stage (k + 1)).FullSubcategory ↦ halfStage k a.obj) d) :
    ∃ (a : (isProper.{u} k).FullSubcategory) (g : (faces k).obj a.obj ⟶ d),
      (faces k).map (fromWhole a.obj) ≫ g = f ∧
        ∀ (b : (isProper.{u} k).FullSubcategory) (g' : (faces k).obj b.obj ⟶ d),
          (faces k).map (fromWhole b.obj) ≫ g' = f → ∃ m : b ⟶ a, (faces k).map m.hom ≫ g = g' := by
  obtain ⟨⟨⟨n, ⟨a⟩⟩, h⟩⟩ := d
  have hn : k ≤ n := leOfHom f.down.hom.1
  have ha : augmentedSimplexDegree a < k := by
    by_cases h₀ : 0 ≤ augmentedSimplexDegree a
    · rcases hd.2 h₀ with h | h
      · exact absurd (show n < k from h) (not_lt.2 hn)
      · exact h.2
    · obtain rfl := eq_star_of_degree_neg h₀
      exact (Int.negSucc_lt_zero 0).trans_le (Int.natCast_nonneg k)
  obtain ⟨x, g, hx, hg, hmin⟩ := Face.exists_image f.down.hom.2.unop
  refine ⟨⟨op ⟨x⟩, fun h ↦ ?_⟩, ⟨ObjectProperty.homMk (homOfLE hn, g.op)⟩,
    ULift.ext (pairs_hom_ext (Quiver.Hom.unop_inj (hg _))), fun b g' hg' ↦ ?_⟩
  · rw [show x = Face.whole k from congrArg (fun z ↦ ULift.down (Opposite.unop z)) h] at hx
    exact absurd ha (not_lt.2 hx)
  · have hb : g'.down.hom.2.unop ≫ (Face.source k).map (fromWhole b.obj).unop.down =
        f.down.hom.2.unop := congrArg (fun z ↦ z.down.hom.2.unop) hg'
    obtain ⟨m⟩ := hmin _ _ _ hb
    refine ⟨ObjectProperty.homMk (Quiver.Hom.op ⟨m⟩), ULift.ext (pairs_hom_ext
      (Quiver.Hom.unop_inj ((cancel_mono
        ((Face.source k).map (fromWhole b.obj).unop.down)).1 ?_)))⟩
    refine Eq.trans ?_ hb.symm
    refine (Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) ?_).trans (hg (m ≫ (fromWhole b.obj).unop.down)))
    exact ((Face.source k).map_comp _ _).symm

/-- The only object of the stage `k + 1` outside the half stage `k` is `(k, [k])`. -/
private theorem eq_faces_whole (d : AsSmall.{u} (stage (k + 1)).FullSubcategory)
    (hd : ¬ objectsOf
      (smallProperty fun a : (stage (k + 1)).FullSubcategory ↦ halfStage k a.obj) d) :
    d = (faces k).obj (op ⟨Face.whole k⟩) := by
  obtain ⟨⟨⟨n, ⟨a⟩⟩, h₁, h₂⟩⟩ := d
  have h₁ : augmentedSimplexDegree a ≤ n := h₁
  have h₂ : 0 ≤ augmentedSimplexDegree a → n < k + 1 := h₂
  have hd : ¬ (augmentedSimplexDegree a ≤ n ∧ (0 ≤ augmentedSimplexDegree a →
    n < k ∨ (n = k ∧ augmentedSimplexDegree a < k))) := hd
  obtain ⟨rfl, h⟩ : n = k ∧ augmentedSimplexDegree a = k := by
    by_contra h
    refine hd ⟨h₁, fun h₀ ↦ ?_⟩
    have := h₂ h₀
    omega
  obtain rfl := eq_of_degree_eq h
  rfl

/-! ### The step -/

variable {C : SSet.{u}} [C.Quasicategory]

/-- The right Kan extension condition for the half stage `k` is a condition on the slice `k`. -/
private theorem isPointwiseRightKan_iff_slice
    (F : smallNerve.{u} (stage (k + 1)).FullSubcategory ⟶ C) :
    IsPointwiseRightKan (smallProperty fun a ↦ halfStage k a.obj) F ↔
      IsPointwiseRightKan (fun x ↦ truncatedDegree x ≤ k - 1)
        (nerveMap (slice (hasSlice_stage_succ k)) ≫ F) := by
  let w : (AsSmall.{u} (Face k))ᵒᵖ := op ⟨Face.whole k⟩
  obtain ⟨e, h₁, h₂⟩ := exists_leftConeIso_nerve (isProper.{u} k).ι
    (fun _ _ h ↦ ObjectProperty.FullSubcategory.ext h) w
    (fun d ↦ ⟨fun h ↦ ⟨⟨d, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.property⟩)
    (fun d ↦ ⟨⟨⟨fromWhole d⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩)
    fun d h ↦ Opposite.unop_injective (ULift.ext (Face.eq_whole_of_hom h.unop.down))
  rw [isPointwiseRightKan_iff_isLimitDiagram_faces h₂]
  refine Iff.trans ?_ (isLimitDiagram_inducedRightCommaCone_iff (faces k)
    (fun a : (isProper.{u} k).FullSubcategory ↦ fromWhole a.obj) halfStage_faces
    exists_last_face h₂ h₁ F)
  rw [isPointwiseRightKan_iff_forall]
  refine ⟨fun h ↦ h _ fun h ↦ ?_, fun h d hd ↦ eq_faces_whole d hd ▸ h⟩
  rcases h.2 (Int.natCast_nonneg k) with h | h
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h.2

/-- Let `C` be a stable quasicategory. A functor on the stage `k + 1` is skeletal if and only if it
is a right Kan extension of its restriction to the half stage `k` and this restriction is
skeletal. -/
theorem isSkeletal_stage_succ_iff (hC : IsStable C)
    (F : smallNerve.{u} (stage (k + 1)).FullSubcategory ⟶ C) :
    IsSkeletal F ↔ IsPointwiseRightKan (smallProperty fun a ↦ halfStage k a.obj) F ∧
      IsSkeletal (pairsInclusion (halfStage_le_stage k) ≫ F) := by
  rw [isPointwiseRightKan_iff_slice, ← isPointwiseLeftKan_iff_isPointwiseRightKan_truncated hC]
  refine ⟨fun hF ↦ ⟨hF.isPointwiseLeftKan k _, hF.restrict _⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun n a h h' h₀ ↦ ?_, fun n h ↦ ?_⟩⟩
  · have hn : n + 1 < k + 1 := h'.2 h₀
    have ha : augmentedSimplexDegree a.unop ≤ n := h.1
    refine (isIso_smallHom_smallNerveMap_comp_iff _ F (succArrow _ _)).1
      (h₂.isIso_succ n a ⟨h.1, fun _ ↦ .inl (Nat.lt_of_succ_lt_succ hn)⟩ ⟨h'.1, fun _ ↦ ?_⟩ h₀)
    change n + 1 < k ∨ (n + 1 = k ∧ augmentedSimplexDegree a.unop < k)
    omega
  · have hn : n < k + 1 := (h (WithInitial.of ⦋n⦌) (le_refl (n : ℤ))).2 (Int.natCast_nonneg n)
    obtain rfl | hn := Nat.lt_succ_iff_lt_or_eq.1 hn |>.symm
    · exact h₁
    · exact h₂.isPointwiseLeftKan n fun a ha ↦ ⟨ha, fun _ ↦ .inl hn⟩

/-- The proper faces as arrows from `(k, [k])` to objects of the half stage. -/
private noncomputable def properFaces (k : ℕ) : (isProper.{u} k).FullSubcategory ⥤
    StructuredArrow ((faces.{u} k).obj (op ⟨Face.whole k⟩))
      (smallFunctor.{u} (ObjectProperty.ιOfLE (halfStage_le_stage k))) where
  obj a := .mk (Y := AsSmall.up.obj (⟨(ULift.down ((faces k).obj a.obj)).obj, halfStage_faces a⟩ :
    (halfStage k).FullSubcategory)) ((faces k).map (fromWhole a.obj))
  map m := StructuredArrow.homMk ⟨ObjectProperty.homMk (ULift.down ((faces k).map m.hom)).hom⟩
    (((faces k).map_comp _ _).symm.trans (congrArg _ (Subsingleton.elim _ _)))
  map_id a := StructuredArrow.hom_ext _ _ (ULift.ext (pairs_hom_ext
    (congrArg (fun z ↦ z.down.hom.2) ((faces k).map_id a.obj))))
  map_comp f g := StructuredArrow.hom_ext _ _ (ULift.ext (pairs_hom_ext
    (congrArg (fun z ↦ z.down.hom.2) ((faces k).map_comp f.hom g.hom))))

/-- Let `C` be a stable quasicategory. Restriction of skeletal functors from the stage `k + 1` to
the half stage `k` is a trivial Kan fibration. -/
theorem trivialKanFibrations_restrictSkeletal_stage_succ (hC : IsStable C) (k : ℕ) :
    trivialKanFibrations (restrictSkeletal C (halfStage_le_stage k)) := by
  refine (isFullInclusion_ιOfLE (halfStage_le_stage k)).trivialKanFibrations_restrictFunctors_right
    (isSkeletal_stage_succ_iff hC) fun F _ d hd ↦ ?_
  rw [eq_faces_whole d hd]
  refine ⟨_, _, properFaces k, fun x hx f ↦ ?_, ?_⟩
  · obtain ⟨a, g, hg, hlast⟩ := exists_last_face x f hx
    refine ⟨a, g, hg, fun b g' hg' ↦ ?_⟩
    obtain ⟨m, hm⟩ := hlast b g' hg'
    exact ⟨m, hm, fun _ _ ↦ Subsingleton.elim _ _⟩
  · obtain ⟨c, hc⟩ := hC.exists_isInfinityLimit
      (nerveMap (properFaces k ⋙ StructuredArrow.proj _ _) ≫ F)
    exact ⟨_, (simplicialOvercategoryVertexEquiv _ c).property,
      (isInfinityLimit_iff_isLimitDiagram _ c).1 hc⟩

end HigherAlgebra.FilteredObjects
