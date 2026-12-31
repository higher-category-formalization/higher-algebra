module

public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.RelativeLimitPrism
import HigherToposTheory.Chapter3.OppositeDiagramNotation
import HigherToposTheory.Chapter6.ArrowClassLocalityCatClassifier
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# CoCartesian sections over a cone

Let `q : E ⟶ B` be a coCartesian fibration. A coCartesian section of `q` over `b : A ⟶ B` is a map
`A ⟶ E` over `B` that sends each edge to a coCartesian edge. We consider the simplicial set
`cocartesianSectionsOp hq b` of Cartesian sections of the opposite map `q.op` over `b.op`. It is the
opposite of the ∞-category of coCartesian sections: a map from `T.op` to it is a map `A ⊗ T ⟶ E`
that is a coCartesian section for each object of `T`. A map of simplicial sets is a categorical
equivalence if and only if its opposite is one, so the results below also hold for the ∞-categories
of coCartesian sections themselves.

## Main results

* `isLimitDiagram_iff_categoricalEquivalences_cocartesianSectionsOpRestriction`: a coCartesian
  fibration over the cone `K◁` is classified by a limit diagram if and only if its coCartesian
  sections over `K◁` restrict to those over `K` by an equivalence. This is HTT, Proposition 3.3.3.1,
  for coCartesian fibrations.
* `categoricalEquivalences_cocartesianSectionsOpRestriction`: the restriction is an equivalence if
  coCartesian sections over `K◁` are relative limit diagrams and coCartesian sections over `K`
  extend to `K◁`.
* `exists_section_of_categoricalEquivalences`: if the restriction is an equivalence, then every
  coCartesian section over `K` extends to `K◁` up to homotopy.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory
  MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (opEdgeMap)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {K E : SSet.{u}}

/-! ### Families of coCartesian sections -/

section Families

variable {A A' B T T' : SSet.{u}} {q : E ⟶ B}

/-- The map `φ : A ⊗ T ⟶ E` over `i : A ⟶ B` is a family of coCartesian sections of `q` over `A`
with parameters in `T`: the edges of `A` go to coCartesian edges for each parameter. -/
private def IsSectionFamily (q : E ⟶ B) (i : A ⟶ B) (φ : A ⊗ T ⟶ E) : Prop :=
  φ ≫ q = fst A T ≫ i ∧ ∀ (e : (Δ[1] : SSet.{u}) ⟶ A) (v : T _⦋0⦌),
    IsCocartesianEdge q (lift e (SSet.const v) ≫ φ)

/-- The section with parameter `x` in a family of sections. -/
private theorem IsSectionFamily.section_comp {i : A ⟶ B} {φ : A ⊗ T ⟶ E} (h : IsSectionFamily q i φ)
    (x : T _⦋0⦌) : (lift (𝟙 A) (SSet.const x) ≫ φ) ≫ q = i := by
  rw [Category.assoc, h.1, lift_fst_assoc, Category.id_comp]

/-- Each section in a family of coCartesian sections is coCartesian. -/
private theorem IsSectionFamily.isCocartesianEdge_section {i : A ⟶ B} {φ : A ⊗ T ⟶ E}
    (h : IsSectionFamily q i φ) (x : T _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ A) :
    IsCocartesianEdge q (e ≫ lift (𝟙 A) (SSet.const x) ≫ φ) := by
  have h' : e ≫ lift (𝟙 A) (SSet.const x) = lift e (SSet.const x) := by
    rw [comp_lift, Category.comp_id, SSet.comp_const]
  rw [← Category.assoc, h']
  exact h.2 e x

variable (hq : IsCartesianFibration (opFunctor.map q)) (b : A ⟶ B)

/-- The opposite of the ∞-category of coCartesian sections of `q` over `b : A ⟶ B`. It is defined as
the simplicial set of Cartesian sections of `q.op` over `b.op`. So a map
`T.op ⟶ cocartesianSectionsOp hq b` is a family of coCartesian sections with parameters in `T`. -/
noncomputable abbrev cocartesianSectionsOp : SSet.{u} :=
  flatMapOver (sharpDiagram (opFunctor.map b))
    (MarkedSSetOver.mk (natural (opFunctor.map q) hq) (opFunctor.map q))

/-- The natural marking of the opposite of `q`, as an object over the opposite of `B`. -/
private noncomputable abbrev target : MarkedSSetOver B.op :=
  MarkedSSetOver.mk (natural (opFunctor.map q) hq) (opFunctor.map q)

/-- The marked map that corresponds to a family of sections. -/
private noncomputable def markedFamily (g : T ⟶ cocartesianSectionsOp hq b) :
    sharp.obj A.op ⊗ flat.obj T ⟶ natural (opFunctor.map q) hq :=
  (markedMapOverEquiv (sharpDiagram (opFunctor.map b)) (target hq) (flat.obj T)
    ((flatHomEquiv T _).symm g)).1

/-- The map of simplicial sets under `markedFamily`. -/
private noncomputable def familyMap (g : T ⟶ cocartesianSectionsOp hq b) : A.op ⊗ T ⟶ E.op :=
  (markedFamily hq b g).hom

private theorem familyMap_comp (g : T ⟶ cocartesianSectionsOp hq b) :
    familyMap hq b g ≫ opFunctor.map q = fst _ _ ≫ opFunctor.map b :=
  congrArg Hom.hom (markedMapOverEquiv (sharpDiagram (opFunctor.map b)) (target hq) (flat.obj T)
    ((flatHomEquiv T _).symm g)).2

private theorem isCartesianEdge_familyMap (g : T ⟶ cocartesianSectionsOp hq b)
    (e : (Δ[1] : SSet.{u}) ⟶ A.op ⊗ T) {v : T _⦋0⦌} (hv : e ≫ snd _ _ = SSet.const v) :
    IsCartesianEdge (opFunctor.map q) (e ≫ familyMap hq b g) :=
  (markedFamily hq b g).map_mem ((mem_tensorObj_marked_iff _ _ _).2
    ⟨trivial, (mem_flat_marked_iff _ _).2 ⟨v, hv.symm⟩⟩)

private theorem familyMap_injective : Function.Injective (familyMap (T := T) hq b) :=
  fun _ _ h ↦ (flatHomEquiv _ _).symm.injective ((markedMapOverEquiv _ _ _).injective
    (Subtype.ext (MarkedSSet.hom_ext h)))

private theorem exists_familyMap_eq {φ : A.op ⊗ T ⟶ E.op}
    (h : φ ≫ opFunctor.map q = fst _ _ ≫ opFunctor.map b)
    (h' : ∀ (e : (Δ[1] : SSet.{u}) ⟶ A.op ⊗ T) (v : T _⦋0⦌), e ≫ snd _ _ = SSet.const v →
      IsCartesianEdge (opFunctor.map q) (e ≫ φ)) :
    ∃ g : T ⟶ cocartesianSectionsOp hq b, familyMap hq b g = φ := by
  let F : (sharpDiagram (opFunctor.map b)).left ⊗ flat.obj T ⟶ (target hq).left :=
    { hom := φ
      map_mem := fun {c} hc ↦ by
        obtain ⟨v, hv⟩ := (mem_flat_marked_iff _ _).1 ((mem_tensorObj_marked_iff _ _ _).1 hc).2
        exact h' c v hv.symm }
  have hF : F ≫ (target hq).hom = fst _ _ ≫ (sharpDiagram (opFunctor.map b)).hom :=
    MarkedSSet.hom_ext h
  refine ⟨flatHomEquiv _ _ ((markedMapOverEquiv _ (target hq) _).symm ⟨F, hF⟩), ?_⟩
  rw [familyMap, markedFamily, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem familyMap_precomp (j : T ⟶ T') (g : T' ⟶ cocartesianSectionsOp hq b) :
    familyMap hq b (j ≫ g) = A.op ◁ j ≫ familyMap hq b g :=
  congrArg Hom.hom (markedMapOverEquiv_comp (sharpDiagram (opFunctor.map b)) (target hq)
    (flat.map j) ((flatHomEquiv T' _).symm g))

/-- The restriction of coCartesian sections along `i : A' ⟶ A`, on the opposite ∞-categories. -/
noncomputable abbrev cocartesianSectionsOpRestriction (i : A' ⟶ A) :
    cocartesianSectionsOp hq b ⟶ cocartesianSectionsOp hq (i ≫ b) :=
  flatMapOverPrecomp (sharpDiagramRestriction (opFunctor.map i) (opFunctor.map b))
    (MarkedSSetOver.mk (natural (opFunctor.map q) hq) (opFunctor.map q))

private theorem familyMap_restriction (i : A' ⟶ A) (g : T ⟶ cocartesianSectionsOp hq b) :
    familyMap hq (i ≫ b) (g ≫ cocartesianSectionsOpRestriction hq b i) =
      opFunctor.map i ▷ T ≫ familyMap hq b g :=
  congrArg Hom.hom (markedMapOverEquiv_comp_precomp (sharpDiagramRestriction (opFunctor.map i)
    (opFunctor.map b)) (target hq) ((flatHomEquiv T _).symm g))

private noncomputable def unopTensor (φ : A.op ⊗ T.op ⟶ E.op) : A ⊗ T ⟶ E :=
  SSet.opEquivalence.fullyFaithfulFunctor.preimage ((opTensorIso A T).hom ≫ φ)

private theorem op_unopTensor (φ : A.op ⊗ T.op ⟶ E.op) :
    opFunctor.map (unopTensor φ) = (opTensorIso A T).hom ≫ φ :=
  SSet.opEquivalence.fullyFaithfulFunctor.map_preimage _

private theorem opFunctor_map_injective {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : opFunctor.map f = opFunctor.map g) : f = g :=
  SSet.opEquivalence.fullyFaithfulFunctor.map_injective h

private theorem opTensorIso_hom_fst : (opTensorIso A T).hom ≫ fst _ _ = opFunctor.map (fst A T) :=
  lift_fst _ _

private theorem opTensorIso_hom_snd : (opTensorIso A T).hom ≫ snd _ _ = opFunctor.map (snd A T) :=
  lift_snd _ _

/-- The family of coCartesian sections that corresponds to a map to the simplicial set of
sections. -/
private noncomputable def sectionFamily (g : T.op ⟶ cocartesianSectionsOp hq b) : A ⊗ T ⟶ E :=
  unopTensor (familyMap hq b g)

private theorem op_sectionFamily (g : T.op ⟶ cocartesianSectionsOp hq b) :
    opFunctor.map (sectionFamily hq b g) = (opTensorIso A T).hom ≫ familyMap hq b g :=
  op_unopTensor _

/-- The map of `sectionFamily` is a family of coCartesian sections. -/
private theorem isSectionFamily_sectionFamily (g : T.op ⟶ cocartesianSectionsOp hq b) :
    IsSectionFamily q b (sectionFamily hq b g) := by
  constructor
  · apply opFunctor_map_injective
    rw [Functor.map_comp, op_sectionFamily, Functor.map_comp, ← opTensorIso_hom_fst,
      Category.assoc, Category.assoc, familyMap_comp]
  · intro e v
    change IsCartesianEdge (opFunctor.map q) (opEdgeMap _)
    rw [opEdgeMap, Functor.map_comp, op_sectionFamily, ← Category.assoc, ← Category.assoc]
    refine isCartesianEdge_familyMap hq b g _ (v := opObjEquiv.symm v) ?_
    rw [Category.assoc, opTensorIso_hom_snd, Category.assoc, ← Functor.map_comp, lift_snd]
    exact (MarkedSSet.unopEdge_injective ((unopEdge_opEdgeMap_self _).trans
      (unopEdge_const (opObjEquiv.symm v)).symm))

/-- A map to the simplicial set of sections is determined by its family. -/
private theorem sectionFamily_injective : Function.Injective (sectionFamily (T := T) hq b) := by
  intro g g' h
  have h₁ := congrArg opFunctor.map h
  rw [op_sectionFamily, op_sectionFamily, cancel_epi] at h₁
  exact familyMap_injective hq b h₁

/-- Every family of coCartesian sections comes from a map to the simplicial set of sections. -/
private theorem exists_sectionFamily_eq {φ : A ⊗ T ⟶ E} (hφ : IsSectionFamily q b φ) :
    ∃ g : T.op ⟶ cocartesianSectionsOp hq b, sectionFamily hq b g = φ := by
  obtain ⟨g, hg⟩ := exists_familyMap_eq hq b (φ := (opTensorIso A T).inv ≫ opFunctor.map φ) (by
      rw [Category.assoc, ← Functor.map_comp, hφ.1, Functor.map_comp, ← opTensorIso_hom_fst,
        Category.assoc, Iso.inv_hom_id_assoc]) fun c v hv ↦ by
    have h : unopEdge (c ≫ (opTensorIso A T).inv) =
        lift (unopEdge (c ≫ fst _ _)) (SSet.const (opObjEquiv v)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, ← unopEdge_comp, ← opTensorIso_hom_fst, Category.assoc,
          Iso.inv_hom_id_assoc]
      · rw [lift_snd, ← unopEdge_comp, ← opTensorIso_hom_snd, Category.assoc,
          Iso.inv_hom_id_assoc, hv, unopEdge_const]
    have h' := hφ.2 (unopEdge (c ≫ fst _ _)) (opObjEquiv v)
    rw [← h, ← unopEdge_comp, Category.assoc] at h'
    rw [← opEdgeMap_unopEdge_self (c ≫ _)]
    exact h'
  refine ⟨g, opFunctor_map_injective ?_⟩
  rw [op_sectionFamily, hg, Iso.hom_inv_id_assoc]

/-- `sectionFamily` is natural in the parameters. -/
private theorem sectionFamily_comp (j : T ⟶ T') (g : T'.op ⟶ cocartesianSectionsOp hq b) :
    sectionFamily hq b (opFunctor.map j ≫ g) = A ◁ j ≫ sectionFamily hq b g := by
  apply opFunctor_map_injective
  rw [Functor.map_comp, op_sectionFamily, op_sectionFamily, familyMap_precomp]
  rfl

/-- The family of a restriction is the restriction of the family. -/
private theorem sectionFamily_restriction (i : A' ⟶ A) (g : T.op ⟶ cocartesianSectionsOp hq b) :
    sectionFamily hq (i ≫ b) (g ≫ cocartesianSectionsOpRestriction hq b i) =
      i ▷ T ≫ sectionFamily hq b g := by
  apply opFunctor_map_injective
  rw [Functor.map_comp, op_sectionFamily, op_sectionFamily, familyMap_restriction]
  rfl

end Families

private theorem comp_op_comp {A X Y Z W : SSet.{u}} (s : A ⟶ X.op) (x : X ⟶ Y) (y : Y ⟶ Z)
    (z : Z ⟶ W) :
    s ≫ opFunctor.map ((x ≫ y) ≫ z) = (s ≫ opFunctor.map x) ≫ opFunctor.map (y ≫ z) := by
  simp only [Functor.map_comp, Category.assoc]

private theorem comp_comp_op {A X Y Z : SSet.{u}} {i : A.op ⟶ Z} {s : Z ⟶ X.op} {j : A ⟶ X}
    (h : i ≫ s = opFunctor.map j) {x : X ⟶ Y} {k : A ⟶ Y} (h' : j ≫ x = k) :
    i ≫ s ≫ opFunctor.map x = opFunctor.map k := by
  rw [← Category.assoc, h, ← h', Functor.map_comp]

/-- A coCartesian fibration over the cone `K◁` is classified by a limit diagram if and only if the
restriction of its coCartesian sections to `K` is an equivalence. -/
theorem isLimitDiagram_iff_categoricalEquivalences_cocartesianSectionsOpRestriction
    {q : E ⟶ simplicialLeftCone K}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶ catInfinity.{u}}
    (hχ : ClassifiesCocartesianFibration q χ) :
    IsLimitDiagram ((uliftLeftConeIso.{u, u + 1} K).inv ≫ χ) ↔
      categoricalEquivalences
        (cocartesianSectionsOpRestriction hχ.2.1 (𝟙 _) (simplicialLeftConeDiagram.app K)) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let B := simplicialLeftCone K
  let hq := hχ.2.1
  let f : L.obj B.op ⟶ catInfinity.{u}.op := opFunctor.map (χ ≫ catInfinityOpposite)
  let Z : MarkedSSetOver (L.obj B.op) :=
    MarkedSSetOver.mk (natural _ (isCartesianFibration_ulift hq)) (L.map (opFunctor.map q))
  have hZ : markedAnodyne.rlp Z.hom := rlp_markedAnodyne_naturalHom _
  have hf : CartesianFibrationClassifiedBy Z f :=
    (classifiesAsCartesian_iff_cartesianFibrationClassifiedBy hq f).1 hχ.2
  let e : simplicialRightCone (L.obj K).op ≅ L.obj B.op :=
    (simplicialLeftConeOpIso (L.obj K)).symm ≪≫
      opFunctor.mapIso (uliftLeftConeIso.{u, u + 1} K).symm
  have he : oppositeLimitConeDiagram
      (((uliftLeftConeIso.{u, u + 1} K).inv ≫ χ) ≫ catInfinityOpposite) = e.hom ≫ f :=
    comp_op_comp _ _ _ _
  have hrlp : markedAnodyne.rlp ((Over.pullback (sharp.map e.hom)).obj Z).hom :=
    markedAnodyne.rlp.pullback_snd _ _ hZ
  have h₁ := isColimitDiagram_iff_cartesianSectionRestriction (e.hom ≫ f) _ hrlp
    (hf.pullback hZ e.hom)
  let i := simplicialLeftConeDiagram.app K
  let i' := simplicialRightConeDiagram.app (L.obj K).op
  let a : L.obj K.op ≅ (L.obj K).op := Iso.refl _
  have hi : L.map (opFunctor.map i) ≫ e.inv = a.hom ≫ i' := by
    refine (Iso.comp_inv_eq e).2 (Eq.trans ?_ (congrArg (· ≫ e.hom) (Category.id_comp i')).symm)
    exact (comp_comp_op (simplicialLeftConeOpIso_inv_diagram (L.obj K))
      (uliftLeftConeIso_diagram.{u, u + 1} K)).symm
  have h₃ := (categoricalEquivalences.arrow_mk_iso_iff (uliftFlatSectionRestrictionIso.{u, u + 1}
    (opFunctor.map q) hq (opFunctor.map (𝟙 B)) a e.symm e.hom (by simp) (opFunctor.map i) i'
      hi)).symm.trans
      (categoricalEquivalences_uliftFunctor_map_iff _)
  have h₄ := categoricalEquivalences.arrow_mk_iso_iff (forget.mapArrow.mapIso
    (markedMapPullbackArrowIso e.hom (sharpDiagramRestriction i' (𝟙 _)) Z))
  exact (isLimitDiagram_comp_iff_of_categoricalEquivalences (K := L.obj K)
    catInfinityOpposite_equivalence _).symm.trans
      ((isLimitDiagram_iff_isColimitDiagram_opposite (K := L.obj K) _).trans
        ((iff_of_eq (congrArg (IsColimitDiagram (K := (L.obj K).op)) he)).trans
          (h₁.trans (h₄.symm.trans h₃))))

/-- Extend a family of coCartesian sections over the cone from the boundary of the simplex of
parameters, if it is given on `K` for all parameters. -/
private theorem exists_family_extension {q : E ⟶ simplicialJoin Δ[0] K} [InnerFibration q]
    (h₁ : ∀ s : simplicialJoin Δ[0] K ⟶ E, s ≫ q = 𝟙 _ →
      (∀ e : (Δ[1] : SSet.{u}) ⟶ _, IsCocartesianEdge q (e ≫ s)) → IsRelativeLimitDiagram q s)
    (h₀ : ∀ t : K ⟶ E, t ≫ q = simplicialJoinInr Δ[0] K →
      (∀ e : (Δ[1] : SSet.{u}) ⟶ K, IsCocartesianEdge q (e ≫ t)) →
        ∃ s : simplicialJoin Δ[0] K ⟶ E, s ≫ q = 𝟙 _ ∧ simplicialJoinInr Δ[0] K ≫ s = t ∧
          ∀ e : (Δ[1] : SSet.{u}) ⟶ _, IsCocartesianEdge q (e ≫ s))
    (n : ℕ) {f : simplicialJoin Δ[0] K ⊗ (∂Δ[n] : SSet.{u}) ⟶ E} {g : K ⊗ Δ[n] ⟶ E}
    (hf : IsSectionFamily q (𝟙 _) f) (hg : IsSectionFamily q (simplicialJoinInr Δ[0] K) g)
    (h : simplicialJoinInr Δ[0] K ▷ _ ≫ f = K ◁ (∂Δ[n]).ι ≫ g) :
    ∃ l : simplicialJoin Δ[0] K ⊗ Δ[n] ⟶ E, IsSectionFamily q (𝟙 _) l ∧
      _ ◁ (∂Δ[n]).ι ≫ l = f ∧ simplicialJoinInr Δ[0] K ▷ _ ≫ l = g := by
  obtain ⟨hf₁, hf₂⟩ := hf
  obtain ⟨hg₁, hg₂⟩ := hg
  rw [Category.comp_id] at hf₁
  have hlift {A T : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ A) (x : T _⦋0⦌) :
      lift e (SSet.const x) = e ≫ lift (𝟙 A) (SSet.const x) := by
    rw [comp_lift, Category.comp_id, SSet.comp_const]
  cases n with
  | zero =>
    let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have ho {A : SSet.{u}} : fst A Δ[0] ≫ lift (𝟙 A) (SSet.const o) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    obtain ⟨s, hs, hst, hs'⟩ := h₀ (lift (𝟙 K) (SSet.const o) ≫ g)
      (by rw [Category.assoc, hg₁, lift_fst_assoc, Category.id_comp])
      fun e ↦ by rw [← Category.assoc, ← hlift]; exact hg₂ e o
    refine ⟨fst _ _ ≫ s, ⟨by rw [Category.assoc, hs], fun e x ↦ ?_⟩, ?_, ?_⟩
    · rw [lift_fst_assoc]
      exact hs' e
    · apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨-, x, hx⟩
      rw [boundary_zero] at hx
      exact hx.elim
    · rw [whiskerRight_fst_assoc, hst, ← Category.assoc, ho, Category.id_comp]
  | succ m =>
    let z := SimplicialSet.JoinPrism.boundaryLast.{u} m.succ_pos
    have h₂ : IsRelativeLimitDiagram q
        (lift (𝟙 (simplicialJoin (Δ[0] : SSet.{u}) K)) (SSet.const z) ≫ f) := by
      have h₂ : IsSectionFamily q (𝟙 _) f := ⟨hf₁.trans (Category.comp_id _).symm, hf₂⟩
      exact h₁ _ (h₂.section_comp z) (h₂.isCocartesianEdge_section z)
    obtain ⟨l, hl, hl₁, hl₂⟩ := SimplicialSet.JoinPrism.fill_cone K (m + 1)
      m.succ_pos q (fst _ _) f g (by rw [hf₁, whiskerLeft_fst]) (by
        rw [hg₁, whiskerRight_fst]) h h₂
    refine ⟨l, ⟨by rw [hl, Category.comp_id], fun e x ↦ ?_⟩, hl₁, hl₂⟩
    let x' : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌ :=
      ⟨x, by rw [boundary_obj_eq_univ 0 (m + 1) m.succ_pos]; trivial⟩
    have hx : lift e (SSet.const x) =
        lift e (SSet.const x') ≫ _ ◁ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι := by
      rw [lift_whiskerLeft, SSet.const_comp]
      rfl
    rw [hx, Category.assoc, hl₁]
    exact hf₂ e x'

/-- Let `q` be an inner fibration over the cone `K◁`. If each coCartesian section of `q` is a limit
diagram relative to `q`, and each coCartesian section over `K` extends to `K◁`, then the restriction
of coCartesian sections to `K` is an equivalence. -/
theorem categoricalEquivalences_cocartesianSectionsOpRestriction {q : E ⟶ simplicialLeftCone K}
    [InnerFibration q] (hq : IsCartesianFibration (opFunctor.map q))
    (h₁ : ∀ s : simplicialLeftCone K ⟶ E, s ≫ q = 𝟙 _ →
      (∀ e : (Δ[1] : SSet.{u}) ⟶ _, IsCocartesianEdge q (e ≫ s)) → IsRelativeLimitDiagram q s)
    (h₀ : ∀ t : K ⟶ E, t ≫ q = simplicialLeftConeDiagram.app K →
      (∀ e : (Δ[1] : SSet.{u}) ⟶ K, IsCocartesianEdge q (e ≫ t)) →
        ∃ s : simplicialLeftCone K ⟶ E, s ≫ q = 𝟙 _ ∧ simplicialLeftConeDiagram.app K ≫ s = t ∧
          ∀ e : (Δ[1] : SSet.{u}) ⟶ _, IsCocartesianEdge q (e ≫ s)) :
    categoricalEquivalences
      (cocartesianSectionsOpRestriction hq (𝟙 _) (simplicialLeftConeDiagram.app K)) := by
  have : InnerFibration (Y := simplicialJoin Δ[0] K) q := ‹_›
  let i := simplicialLeftConeDiagram.app K
  let R := cocartesianSectionsOpRestriction hq (𝟙 _) i
  have key (n : ℕ) : HasLiftingProperty (opFunctor.map (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι)
      R := by
    refine ⟨fun {u v} sq ↦ ?_⟩
    obtain ⟨hf₁, hf₂⟩ := isSectionFamily_sectionFamily hq (𝟙 _) u
    obtain ⟨hg₁, hg₂⟩ := isSectionFamily_sectionFamily hq (i ≫ 𝟙 _) v
    have h := congrArg (sectionFamily hq (i ≫ 𝟙 _)) sq.w
    rw [sectionFamily_restriction, sectionFamily_comp] at h
    obtain ⟨l, hl, hl₁, hl₂⟩ : ∃ l : simplicialLeftCone K ⊗ Δ[n] ⟶ E, IsSectionFamily q (𝟙 _) l ∧
        _ ◁ (∂Δ[n]).ι ≫ l = sectionFamily hq (𝟙 _) u ∧
          i ▷ _ ≫ l = sectionFamily hq (i ≫ 𝟙 _) v := by
      exact exists_family_extension (K := K) (q := q) h₁ h₀ n ⟨hf₁, hf₂⟩
        ⟨hg₁.trans (congrArg (fst K _ ≫ ·) (Category.comp_id _)), hg₂⟩ h
    obtain ⟨w, hw⟩ := exists_sectionFamily_eq hq (𝟙 _) hl
    refine ⟨⟨w, sectionFamily_injective hq _ ?_, sectionFamily_injective hq _ ?_⟩⟩
    · rw [sectionFamily_comp, hw, hl₁]
    · rw [sectionFamily_restriction, hw, hl₂]
  apply SSet.categoricalEquivalence_of_rlp_monomorphisms
  have : opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have h₂ : (monomorphisms SSet.{u}).rlp (opFunctor.map R) := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact (SSet.opEquivalence.symm.toAdjunction.hasLiftingProperty_iff _ _).1 (key n)
  intro A C j hj
  have : Mono j := hj
  exact (opFunctor.hasLiftingProperty_iff_of_isEquivalence j R).1
    (h₂ (opFunctor.map j) (monomorphisms.infer_property _))

/-- A map out of the point is constant. -/
private theorem eq_const_of_isTerminal {P X : SSet.{u}} (hP : IsTerminal P) (o : P _⦋0⦌)
    (f : P ⟶ X) : f = SSet.const (f.app (op ⦋0⦌) o) := by
  rw [← SSet.const_comp, hP.hom_ext (SSet.const o) (𝟙 P), Category.id_comp]

/-- An edge of `X`, as an edge of the opposite simplicial set. -/
private def opEdge {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    Edge (X := X.op) (opObjEquiv.symm y) (opObjEquiv.symm x) where
  edge := opObjEquiv.symm e.edge
  src_eq := (op_δ X 1 _).trans (congrArg opObjEquiv.symm e.tgt_eq)
  tgt_eq := (op_δ X 0 _).trans (congrArg opObjEquiv.symm e.src_eq)

/-- Suppose that the restriction of coCartesian sections along `i : A' ⟶ A` is an equivalence. Then
each coCartesian section `t` over `A'` is homotopic, through equivalences, to the restriction of a
coCartesian section `s` over `A`. -/
theorem exists_section_of_categoricalEquivalences {A A' B : SSet.{u}} {q : E ⟶ B}
    (hq : IsCartesianFibration (opFunctor.map q)) (b : A ⟶ B) (i : A' ⟶ A)
    (hR : categoricalEquivalences (cocartesianSectionsOpRestriction hq b i)) {t : A' ⟶ E}
    (ht : t ≫ q = i ≫ b) (ht' : ∀ e : (Δ[1] : SSet.{u}) ⟶ A', IsCocartesianEdge q (e ≫ t)) :
    ∃ (s : A ⟶ E) (φ : A' ⊗ Δ[1] ⟶ E), s ≫ q = b ∧
      (∀ e : (Δ[1] : SSet.{u}) ⟶ A, IsCocartesianEdge q (e ≫ s)) ∧ φ ≫ q = fst _ _ ≫ i ≫ b ∧
        ι₀ ≫ φ = i ≫ s ∧ ι₁ ≫ φ = t ∧
          ∀ a : A' _⦋0⦌, Nonempty
            (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 _) ≫ φ))).InvStruct := by
  have : (cocartesianSectionsOp hq b).Quasicategory := quasicategory_flatMapOver_natural _ hq
  have : (cocartesianSectionsOp hq (i ≫ b)).Quasicategory := quasicategory_flatMapOver_natural _ hq
  obtain ⟨g, -, hg⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hR
  obtain ⟨H, hH₀, hH₁⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentCylinder_of_functionSpaceIsoClass_eq hg
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hP : IsTerminal (Δ[0] : SSet.{u}).op :=
    stdSimplex.isTerminalObj₀.ofIso (stdSimplex.opIso ⦋0⦌).symm
  obtain ⟨t', ht''⟩ := exists_sectionFamily_eq hq (i ≫ b) (T := Δ[0]) (φ := fst A' _ ≫ t)
    ⟨by rw [Category.assoc, ht], fun e v ↦ by rw [lift_fst_assoc]; exact ht' e⟩
  let J := coherentIso.{u}
  let τ := t'.app (op ⦋0⦌) (opObjEquiv.symm o)
  have hτ : t' = SSet.const τ := eq_const_of_isTerminal hP _ _
  let v : J.op.op ⟶ cocartesianSectionsOp hq (i ≫ b) :=
    opFunctorCompOpFunctorIso.hom.app J ≫ lift (SSet.const τ) (𝟙 J) ≫ H
  let F := sectionFamily hq (i ≫ b) v
  let S := sectionFamily hq b (t' ≫ g)
  have hS := isSectionFamily_sectionFamily hq b (t' ≫ g)
  have hF := isSectionFamily_sectionFamily hq (i ≫ b) v
  -- the member of the family `F` at a vertex of `J.op`
  have key (x : J _⦋0⦌) : lift (𝟙 A') (SSet.const (opObjEquiv.symm x)) ≫ F =
      lift (𝟙 A') (SSet.const o) ≫ sectionFamily hq (i ≫ b)
        (t' ≫ lift (𝟙 _) (SSet.const x) ≫ H) := by
    have h : opFunctor.map (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ J.op) ≫ v =
        t' ≫ lift (𝟙 _) (SSet.const x) ≫ H := by
      rw [eq_const_of_isTerminal hP (opObjEquiv.symm o) (_ ≫ v),
        eq_const_of_isTerminal hP (opObjEquiv.symm o) (t' ≫ _)]
      have h₁ := const_app_zero_vertex (A := (Δ[0] : SSet.{u})) (opObjEquiv.symm x : J.op _⦋0⦌) o
      have h₂ (z : J _⦋0⦌) := const_app_zero_vertex (A := J) τ z
      have h₃ := const_app_zero_vertex x τ
      refine congrArg SSet.const (congrArg (H.app (op ⦋0⦌)) ?_)
      refine Prod.ext ?_ ?_
      · exact h₂ _
      · exact (congrArg opObjEquiv h₁).trans h₃.symm
    rw [← h, sectionFamily_comp, lift_whiskerLeft_assoc, SSet.comp_const]
  let ε : Edge (X := J.op) (opObjEquiv.symm coherentIso.x₀) (opObjEquiv.symm coherentIso.x₁) :=
    opEdge coherentIso.inv
  refine ⟨lift (𝟙 A) (SSet.const o) ≫ S, A' ◁ SSet.yonedaEquiv.symm ε.edge ≫ F, hS.section_comp o,
    fun e ↦ hS.isCocartesianEdge_section o e, ?_, ?_, ?_, fun a ↦ ?_⟩
  · rw [Category.assoc, hF.1, whiskerLeft_fst_assoc]
  · have h := key coherentIso.x₀
    rw [hH₀, ← Category.assoc t', sectionFamily_restriction] at h
    rw [ι₀, lift_whiskerLeft_assoc, SSet.const_comp, Quasicategories.edge_app_zero, h]
    rfl
  · have h := key coherentIso.x₁
    rw [hH₁, Category.comp_id, ht'', lift_fst_assoc, Category.id_comp] at h
    rw [ι₁, lift_whiskerLeft_assoc, SSet.const_comp, Quasicategories.edge_app_one, h]
  · obtain ⟨I⟩ := (nonempty_invStruct_unop_iff (X := J) ε.edge).1
      ⟨coherentIso.invStructHom.invStructInv.ofEq rfl⟩
    refine ⟨(I.map (lift (SSet.const a) (𝟙 _) ≫ F)).ofEq ?_⟩
    have h : lift (SSet.const a) (SSet.yonedaEquiv.symm ε.edge) ≫ F =
        SSet.yonedaEquiv.symm ((lift (SSet.const a) (𝟙 _) ≫ F).app _ ε.edge) := by
      rw [← SSet.yonedaEquiv_symm_comp, comp_lift_assoc, SSet.comp_const, Category.comp_id]
    rw [lift_whiskerLeft_assoc, Category.id_comp, h, Equiv.apply_symm_apply]
    rfl

end HigherAlgebra.Quasicategory
