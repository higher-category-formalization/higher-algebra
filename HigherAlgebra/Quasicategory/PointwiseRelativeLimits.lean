module

public import HigherAlgebra.Quasicategory.FiberwiseDiagrams
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherAlgebra.Quasicategory.RelativeLimitBaseChange
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter4.OrdinaryNerveJoinCones
import HigherToposTheory.Chapter4.LeftConeCofinalReduction
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.ConeNaturality
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import LeanFormalizations.Quasicategories.NerveJoin

/-!
# Pointwise relative limits in diagrams in the fibers

To detect a relative limit, change base to the joins of simplices with the cone shape.
When the index is an ordinary category without a weakly initial object, the tautological
cone in each join is an absolute limit. The ordinary pointwise limit theorem then applies.
For a general shape use a left cofinal nerve, taking its product with the walking cospan
so no object admits arrows to every object.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (snd)
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Quasicategory

variable {I K X Y : SSet.{u}}

private theorem relative_iff_of_limit [Y.Quasicategory] (p : X ⟶ Y) [InnerFibration p]
    {c : simplicialLeftCone I ⟶ X} (h : IsLimitDiagram (c ≫ p)) :
    IsRelativeLimitDiagram p c ↔ IsLimitDiagram c := by
  rw [isRelativeLimitDiagram_iff_comp p (terminal.from Y)
    ((isRelativeLimitDiagram_terminal_iff _).2 h), terminal.comp_from,
    isRelativeLimitDiagram_terminal_iff]

private theorem const_eval (k : K _⦋0⦌) (Y : SSet.{u}) :
    curry (snd K Y) ≫ evalAtVertex k Y = 𝟙 Y := by
  rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd]

open fiberwiseDiagrams

/-- Change base from `Y` to `Z`, where the underlying cone is a limit. -/
private theorem relative_after_baseChange {Z : SSet.{u}} [Z.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p] (σ : Z ⟶ Y)
    (c : simplicialLeftCone I ⟶ pullback (proj K p) σ)
    (hb : IsLimitDiagram (c ≫ pullback.snd _ _))
    (h : ∀ k : K _⦋0⦌, IsRelativeLimitDiagram p
      (c ≫ pullback.fst _ _ ≫ ι K p ≫ evalAtVertex k X)) :
    IsRelativeLimitDiagram (pullback.snd _ _) c := by
  let q := pullback.snd p σ
  let i := pullback.fst p σ
  let b := pullback.snd (proj K p) σ
  let g := pullback.fst (proj K p) σ ≫ ι K p
  let r := curry (snd K Z)
  have w : σ ≫ curry (snd K Y) = r ≫ (ihom K).map σ := by
    rw [← curry_natural_left, ← curry_natural_right, CartesianMonoidalCategory.whiskerLeft_snd]
  have outer : IsPullback g b ((ihom K).map p) (r ≫ (ihom K).map σ) := by
    rw [← w]
    exact (IsPullback.of_hasPullback (proj K p) σ).paste_horiz
      (IsPullback.of_hasPullback _ _)
  have sq : IsPullback ((ihom K).map i) ((ihom K).map q)
      ((ihom K).map p) ((ihom K).map σ) :=
    (IsPullback.of_hasPullback p σ).map (ihom K)
  have comm : g ≫ (ihom K).map p = (b ≫ r) ≫ (ihom K).map σ :=
    outer.w.trans (Category.assoc _ _ _).symm
  let m := sq.lift g (b ≫ r) comm
  have hm : m ≫ (ihom K).map i = g := sq.lift_fst _ _ _
  have hn : m ≫ (ihom K).map q = b ≫ r := sq.lift_snd _ _ _
  have pb : IsPullback m b ((ihom K).map q) r :=
    .of_right (by rw [hm]; exact outer) hn sq
  have : (pullback p σ).Quasicategory := quasicategory_of_innerFibration q
  have base (k : K _⦋0⦌) : IsLimitDiagram ((c ≫ m) ≫ (ihom K).map q ≫ evalAtVertex k Z) := by
    erw [Category.assoc, ← Category.assoc m, hn, Category.assoc, const_eval, Category.comp_id]
    exact hb
  apply isRelativeLimitDiagram_of_isPullback pb
  apply (relative_iff_of_limit _ (isLimitDiagram_functor_of_pointwise _ (fun k ↦ by
    erw [Category.assoc]
    exact base k))).2
  apply isLimitDiagram_functor_of_pointwise
  intro k
  apply (relative_iff_of_limit q (by
    erw [Category.assoc, ← ihom_map_comp_evalAtVertex]
    exact base k)).1
  apply isRelativeLimitDiagram_of_isPullback (IsPullback.of_hasPullback p σ)
  change IsRelativeLimitDiagram p (((c ≫ m) ≫ evalAtVertex k _) ≫ i)
  erw [Category.assoc, ← ihom_map_comp_evalAtVertex, Category.assoc, ← Category.assoc m, hm]
  simpa only [g, Category.assoc] using h k

section
variable (J : Type u) [SmallCategory J] (hJ : ∀ j : J, (∀ k : J, Nonempty (j ⟶ k)) → False)

include hJ in
/-- In the join of a category with the cone on `J`, any cone on the copy of `J` must start
outside that copy. Then its factorization through the cone point is unique. -/
private theorem limit_tautological (D : Type u) [SmallCategory D] :
    Nonempty (IsLimit (joinCone (Join.inclRight D (Join (ULift.{u} (Fin 1)) J)))) := by
  let W := Join.inclRight D (Join (ULift.{u} (Fin 1)) J)
  have key (x : Join D (Join (ULift.{u} (Fin 1)) J)) (f : ∀ j : J, x ⟶ W.obj (Join.right j)) :
      Nonempty (x ⟶ (joinCone W).pt) ∧ Subsingleton (x ⟶ (joinCone W).pt) ∧
        ∀ j : J, Subsingleton (x ⟶ W.obj (Join.right j)) := by
    rcases x with d | (i | j)
    · exact ⟨⟨Join.edge _ _⟩, ⟨fun _ _ ↦ Subsingleton.elim (α := PUnit) _ _⟩,
        fun _ ↦ ⟨fun _ _ ↦ Subsingleton.elim (α := PUnit) _ _⟩⟩
    · have hi : i = ULift.up 0 := Subsingleton.elim _ _
      subst i
      exact ⟨⟨𝟙 _⟩, ⟨fun _ _ ↦ ULift.down_injective (ULift.down_injective
        (Subsingleton.elim (α := (ULift.up (0 : Fin 1) : (ULift.{u} (Fin 1))) ⟶ ULift.up 0) _ _))⟩,
        fun _ ↦ ⟨fun _ _ ↦ ULift.down_injective (Subsingleton.elim (α := PUnit) _ _)⟩⟩
    · exact (hJ j fun k ↦ ⟨(f k).down.down⟩).elim
  exact ⟨IsLimit.mk (fun s ↦ (key s.pt s.π.app).1.some)
    (fun s j ↦ (key s.pt s.π.app).2.2 j |>.elim _ _)
    (fun s _ _ ↦ (key s.pt s.π.app).2.1.elim _ _)⟩

private theorem relative_nerve (p : X ⟶ Y) [InnerFibration p]
    (h : ∀ j : J, (∀ k : J, Nonempty (j ⟶ k)) → False)
    (c : simplicialLeftCone (nerve J) ⟶ fiberwiseDiagrams K p)
    (hc : ∀ k : K _⦋0⦌, IsRelativeLimitDiagram p (c ≫ ι K p ≫ evalAtVertex k X)) :
    IsRelativeLimitDiagram (proj K p) c := by
  rw [isRelativeLimitDiagram_iff]
  refine trivialKanFibrations_relativeComparison_of_forall_stdSimplex _ _ _ ?_
  intro n σ c' hc' hb'
  let D := ULift.{u} (Fin (n + 1))
  let e := simplicialJoinBifunctor.mapIso
    (Iso.prod (stdSimplex.isoNerve.{u} 0) (Iso.refl (nerve J))) ≪≫
    (nerveJoinIso (ULift.{u} (Fin 1)) J).symm
  let e' : simplicialJoin (Δ[n] : SSet.{u}) (simplicialLeftCone (nerve J)) ≅
      nerve (Join D (Join (ULift.{u} (Fin 1)) J)) :=
    simplicialJoinBifunctor.mapIso (Iso.prod (stdSimplex.isoNerve.{u} n) e) ≪≫
    (nerveJoinIso D _).symm
  have : (simplicialJoin (Δ[n] : SSet.{u}) (simplicialLeftCone (nerve J))).Quasicategory :=
    quasicategory_of_iso e'
  refine (isRelativeLimitDiagram_iff _ c').1 (relative_after_baseChange
    (Z := simplicialJoin (Δ[n] : SSet.{u}) (simplicialLeftCone (nerve J))) p σ c' ?_ ?_)
  · erw [hb']
    apply (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e'.hom) _).1
    have eq : simplicialJoinInr _ _ ≫ e'.hom =
        e.hom ≫ nerveMap (Join.inclRight D (Join (ULift.{u} (Fin 1)) J)) := by
      change simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map
        ((stdSimplex.isoNerve n).hom ×ₘ e.hom) ≫ (nerveJoinIso D _).inv = _
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
      exact congrArg (e.hom ≫ ·) (LeanFormalizations.Quasicategories.nerveJoinIso_inr D _)
    erw [eq]
    exact (isLimitDiagram_nerveJoin_iff _).2 (limit_tautological J h D)
  · intro k
    erw [← Category.assoc c', hc']
    exact hc k

end

open LeanFormalizations.Quasicategories (IsLeftCofinal)

/-- Projection off a walking cospan is left cofinal. The opposite comma categories
have initial objects given by the central vertex of the cospan. -/
private theorem leftCofinal_cospan (J : Type u) [SmallCategory J] :
    IsLeftCofinal (nerveMap (CategoryTheory.Prod.fst J WalkingCospan)) := by
  let F := CategoryTheory.Prod.fst J WalkingCospan
  have hc : IsCofinal (nerveMap F.op) := by
    refine (isCofinal_nerveMap_iff _).2 fun j ↦ ?_
    let z : StructuredArrow j F.op :=
      StructuredArrow.mk (Y := op (j.unop, WalkingCospan.one)) (𝟙 j)
    refine isWeaklyContractible_nerve_of_isInitial (c := z) ?_
    let term : ∀ k : WalkingCospan, k ⟶ WalkingCospan.one := by
      rintro (_ | i)
      · exact 𝟙 _
      · exact WidePullbackShape.Hom.term i
    refine IsInitial.ofUniqueHom (fun y ↦ StructuredArrow.homMk
      (CategoryTheory.Prod.mkHom y.hom.unop (term _)).op (Category.id_comp _)) ?_
    intro y g
    have hg : F.op.map g.right = y.hom := (Category.id_comp _).symm.trans (StructuredArrow.w g)
    apply StructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    apply CategoryTheory.Prod.hom_ext
    · exact congrArg Quiver.Hom.unop hg
    · exact Subsingleton.elim _ _
  apply (isLeftCofinal_iff_isCofinal_opFunctor _).2
  apply (isCofinal_comp_iff (isCofinal_of_isIso (nerveOpIso (J × WalkingCospan)).hom) _).1
  rw [← nerveMap_op_comp_nerveOpIso_hom]
  exact hc.comp (isCofinal_of_isIso _)

private theorem no_source_cospan (J : Type u) [SmallCategory J] (j : J × WalkingCospan)
    (h : ∀ k : J × WalkingCospan, Nonempty (j ⟶ k)) : False := by
  obtain ⟨x, k⟩ := j
  have hl : WidePullbackShape.Hom k WalkingCospan.left := (h (x, WalkingCospan.left)).some.2
  have hr : WidePullbackShape.Hom k WalkingCospan.right := (h (x, WalkingCospan.right)).some.2
  cases hl
  cases hr

private theorem relative_iff_leftCofinal {A : SSet.{u}} [Y.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p] {j : A ⟶ I} (hj : IsLeftCofinal j)
    (c : simplicialLeftCone I ⟶ X) : IsRelativeLimitDiagram p c ↔
      IsRelativeLimitDiagram p (simplicialLeftConeFunctor.map j ≫ c) := by
  have := quasicategory_of_innerFibration p
  have : X.op.Quasicategory := quasicategory_op
  have : Y.op.Quasicategory := quasicategory_op
  have : InnerFibration (opFunctor.map p) := (innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
      (mem_innerFibrations p))
  have hj' := (isLeftCofinal_iff_isCofinal_opFunctor _).1 hj
  have eq := CoskeletalHypercoverEffectivity.FiniteMatchingComparison.oppositeLimitConeDiagram_map j c
  refine (isRelativeColimitDiagram_iff_relativeColimits _ _).trans
    ((trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal
      (opFunctor.map p) hj' (oppositeLimitConeDiagram c)).trans
        (Iff.trans ?_ (isRelativeColimitDiagram_iff_relativeColimits _ _).symm))
  exact iff_of_eq (congrArg (HigherToposTheory.IsRelativeColimitDiagram (opFunctor.map p)) eq.symm)

/-- Let `p` be an inner fibration over a quasicategory. A cone of diagrams in the fibers
is a limit relative to the diagram projection if evaluating at each vertex of the diagram
shape gives a limit relative to `p`. Neither shape needs to be a quasicategory. -/
theorem isRelativeLimitDiagram_fiberwiseDiagrams_of_pointwise [Y.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p] (c : simplicialLeftCone I ⟶ fiberwiseDiagrams K p)
    (h : ∀ k : K _⦋0⦌, IsRelativeLimitDiagram p (c ≫ ι K p ≫ evalAtVertex k X)) :
    IsRelativeLimitDiagram (proj K p) c := by
  obtain ⟨J, _, j, hj⟩ := exists_isLeftCofinal_nerve I
  have hf := (leftCofinal_cospan J).comp hj
  apply (relative_iff_leftCofinal _ hf c).2
  apply relative_nerve _ p (no_source_cospan J)
  intro k
  rw [Category.assoc]
  exact (relative_iff_leftCofinal p hf _).1 (h k)

end HigherAlgebra.Quasicategory
