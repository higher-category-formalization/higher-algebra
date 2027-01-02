module

public import HASpec.Ch02.S04.S04.I003
-- We use the private definitions that describe the wreath product as in the statement: `family`,
-- `inputNerveMap`, `wreath`, `InertEdge` and `WreathMarked` for the simplicial set and its marking,
-- and `Input`, `total`, `SequenceVertex`, `SequenceArrow` and `FlattenRule` for its projection.
-- The bijection `inputPosition` with `inputPosition_val` numbers the elements of a block sum.
import all HABook.Ch02.S04.S04.I001
import HigherAlgebra.Operad.ConstantDiagramsComparison
import HigherAlgebra.Quasicategory.ProductFiberSquares

/-!
# The product and the wreath product of two ∞-operads

The theorem follows from `simplicialGeometricWeakEquivalences_precomp_constant`. Here we identify
the two ∞-preoperads with base changes of the families of constant and of arbitrary diagrams.
-/

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.FinitePointed (ChosenInput)
open HigherAlgebra.FinitePointed.ChosenInput (vertex vertex_projection inputEdge
  inputEdge_projection)
open HigherAlgebra.Quasicategory (isPullback_snd_whiskerLeft)
open HigherAlgebra.Operad HigherAlgebra.Operad.CoproductDiagrams
open HigherToposTheory (MarkedSSet MarkedSSetOver nerveEdge)
open HigherToposTheory.CocartesianSliceExponentials
open scoped Simplicial

universe u

namespace HABook

/-- The values of the transpose of a diagram are its components. -/
private theorem transpose_eq_component {K L C : SSet.{u}} (f : K ⟶ (family C).left)
    (z : L ⟶ pullback inputNerveMap.{u} (f ≫ (family C).hom)) {g : L ⟶ nerve ChosenInput.{u}}
    (hg : z ≫ pullback.fst _ _ = g) {f' : L ⟶ (family C).left}
    (hf : z ≫ pullback.snd _ _ ≫ f = f') (h : f' ≫ (family C).hom = g ≫ inputNerveMap) :
    z ≫ simplexTranspose inputNerveMap.{u} f = component f' g h := by
  subst hg
  have h' : (z ≫ pullback.snd _ _) ≫ f ≫ (family C).hom =
      (z ≫ pullback.fst _ _) ≫ inputNerveMap := by
    rw [← h, ← hf, Category.assoc, Category.assoc, Category.assoc]
  let F : Over.mk (f ≫ (family C).hom) ⟶ family C := Over.homMk f
  have e := component_classify_symm _ (classify _ C F) (z ≫ pullback.snd _ _) _ h'
  refine Eq.trans ?_ (e.symm.trans (component_congr ?_ rfl _))
  · have e' : simplexTranspose inputNerveMap.{u} f =
        (pullbackSymmetry _ _).hom ≫ classify _ C F :=
      ((Iso.hom_inv_id_assoc _ _).trans (Category.comp_id _)).symm
    rw [e', ← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp
  · rw [Equiv.symm_apply_apply, ← hf]
    exact Category.assoc _ _ _

private theorem sequenceVertex_of_component {M : FinitePointed.{u}}
    {A : Input M → FinitePointed.{u}}
    {x : (Δ[0] : SSet.{u}) ⟶ (family FinitePointed.nerve.{u}).left}
    (hx : x ≫ (family _).hom = HigherToposTheory.NerveSimplices.point.{u, u} M)
    (hA : ∀ i h, component x (vertex M i) h =
      HigherToposTheory.NerveSimplices.point.{u, u} (A i)) :
    SequenceVertex (J := FinitePointed.{u}) ⟨M, A⟩ x := by
  refine ⟨hx.trans (SSet.yonedaEquiv_symm_zero _), fun i z hz ↦ ?_⟩
  have h : z ≫ pullback.snd _ _ ≫ x = x := by
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (z ≫ _) (𝟙 _), Category.id_comp]
  exact (transpose_eq_component x z (hz.trans (SSet.yonedaEquiv_symm_zero _).symm) h
    (hx.trans (vertex_projection M i).symm)).trans ((hA i _).trans (SSet.yonedaEquiv_symm_zero _))

/-- The projection of the wreath product is given by block sums. -/
private noncomputable def blockSum {Φ : (family FinitePointed.nerve.{u}).left ⟶
    FinitePointed.nerve.{u}} (hΦ : FlattenRule Φ) : BlockSum Φ where
  obj M A := total ⟨M, A⟩
  equiv M A := inputPosition ⟨M, A⟩
  comp_eq_point x hx hA := (hΦ.1 ⟨_, _⟩ x (sequenceVertex_of_component hx fun i _ ↦ hA i)).trans
    (SSet.yonedaEquiv_symm_zero _).symm
  exists_comp_eq_edge {M N α A D} e he f hA hD hf := by
    have h₁ := HigherToposTheory.NerveSimplices.edge_source.{u, u} α
    have h₀ := HigherToposTheory.NerveSimplices.edge_target.{u, u} α
    obtain ⟨g, hg, hr⟩ := hΦ.2 ⟨M, A⟩ ⟨N, D⟩ ⟨α, f⟩ e
      ⟨he, sequenceVertex_of_component (by rw [Category.assoc, he, h₁]) hA,
        sequenceVertex_of_component (by rw [Category.assoc, he, h₀]) hD, fun i j h z hz hz' ↦ by
          have h' : z ≫ pullback.snd _ _ ≫ e = e := by
            rw [← Category.assoc, hz, Category.id_comp]
          exact (transpose_eq_component e z hz' h' _).trans (hf i j h)⟩
    refine ⟨g, hg, fun s t ↦ (hr _ _).trans ⟨?_, fun ⟨h, hs⟩ ↦ ⟨s.1, t.1, h, s.2, t.2, hs,
      (inputPosition_val _ _ _).symm, (inputPosition_val _ _ _).symm⟩⟩⟩
    rintro ⟨i, j, h, a, b, hab, hi, hj⟩
    obtain rfl : (⟨i, a⟩ : Σ i, Input (A i)) = s := (inputPosition _).injective
      (ULift.ext (Fin.ext ((inputPosition_val _ _ _).trans hi)))
    obtain rfl : (⟨j, b⟩ : Σ i, Input (D i)) = t := (inputPosition _).injective
      (ULift.ext (Fin.ext ((inputPosition_val _ _ _).trans hj)))
    exact ⟨h, hab⟩

variable {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) (q : Y ⟶ FinitePointed.nerve.{u})

/-- The map that repeats the second variable is the constant diagram. -/
private theorem repeat_eq_constant :
    ((transposeEquiv inputNerveMap.{u} (fst X Y ≫ p) Y).symm (pullback.snd _ _ ≫ snd X Y)).left =
      lift (snd X Y) (fst X Y ≫ p) ≫ constant Y := by
  have e : (transposeEquiv inputNerveMap.{u} (fst X Y ≫ p) Y).symm (pullback.snd _ _ ≫ snd X Y) =
      (classify (fst X Y ≫ p) Y).symm (pullback.fst _ _ ≫ snd X Y) :=
    congrArg (transposeEquiv inputNerveMap.{u} (fst X Y ≫ p) Y).symm
      (((pullbackSymmetry_hom_comp_fst_assoc _ _ _).symm.trans (Category.comp_id _).symm).trans
        (Category.assoc _ _ _))
  rw [e]
  have h₀ := Over.w ((classify (fst X Y ≫ p) Y).symm (pullback.fst _ _ ≫ snd X Y))
  refine CoproductDiagrams.hom_ext (h₀.trans ?_) fun n x g hg ↦ ?_
  · rw [Category.assoc, constant_comp_hom, CartesianMonoidalCategory.lift_snd]
    rfl
  · have hg' : x ≫ fst X Y ≫ p = g ≫ nerveMap ChosenInput.projection :=
      ((Category.assoc _ _ _).trans (congrArg (x ≫ ·) h₀)).symm.trans hg
    refine (component_classify_symm _ _ x g hg').trans ?_
    rw [component_congr (Category.assoc _ _ _).symm rfl, component_constant, Category.assoc,
      CartesianMonoidalCategory.lift_fst, pullback.lift_fst_assoc]

/-- The product of `X` and `Y` is the base change of `Y × N(Fin⁎)` along `X ⟶ N(Fin⁎)`. -/
private theorem isPullback_product :
    IsPullback (fst X Y) (lift (snd X Y) (fst X Y ≫ p)) p (snd Y FinitePointed.nerve.{u}) := by
  refine (isPullback_snd_whiskerLeft Y p).of_iso (β_ Y X) (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · simp
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  · simp
  · simp

variable [X.Quasicategory] [Y.Quasicategory]

/-- An edge of the wreath product is marked if and only if its two components are marked. -/
private theorem mem_wreath_iff (e : (Δ[1] : SSet.{u}) ⟶ wreath p Y) :
    e ∈ (MarkedSSet.ofEdges (wreath p Y) {e | WreathMarked p q e}).marked ↔
      e ≫ pullback.fst _ _ ∈ (naturalPreoperad p).obj.left.marked ∧
        e ≫ pullback.snd _ _ ∈ (inertFamily q).marked := by
  have h (e : (Δ[1] : SSet.{u}) ⟶ wreath p Y) : WreathMarked p q e ↔
      e ≫ pullback.fst _ _ ∈ (naturalPreoperad p).obj.left.marked ∧
        e ≫ pullback.snd _ _ ∈ (inertFamily q).marked := by
    rw [marked_naturalPreoperad]
    have hb : (e ≫ pullback.fst _ _) ≫ p = (e ≫ pullback.snd _ _) ≫ (family Y).hom := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    refine and_congr_right fun h₁ ↦ ⟨fun h₂ ↦ ⟨hb ▸ h₁.1, fun g hg ↦ ?_⟩, fun h₂ t ht ↦ ?_⟩
    · have h₃ := h₂ (pullback.lift g (𝟙 _) (by rw [← hg, Category.id_comp]))
        (pullback.lift_snd _ _ _)
      rwa [transpose_eq_component _ _ (pullback.lift_fst _ _ _) (by
        rw [pullback.lift_snd_assoc, Category.id_comp]) hg] at h₃
    · have h₃ : (e ≫ pullback.snd _ _) ≫ (family Y).hom =
          (t ≫ pullback.fst _ _) ≫ inputNerveMap := by
        rw [Category.assoc t, pullback.condition, ← Category.assoc t, ht, Category.id_comp]
      rw [transpose_eq_component _ t rfl (by rw [← Category.assoc, ht, Category.id_comp]) h₃]
      exact h₂.2 _ _
  refine ⟨?_, fun h' ↦ .inl ((h e).2 h')⟩
  rintro (h' | ⟨x, rfl⟩)
  · exact (h e).1 h'
  · rw [SSet.const_comp, SSet.const_comp]
    exact ⟨MarkedSSet.const_mem _ _, MarkedSSet.const_mem _ _⟩

/-- An edge of the product is marked if and only if its images in `X` and in the family of constant
diagrams are marked. -/
private theorem mem_product_iff (e : (Δ[1] : SSet.{u}) ⟶ X ⊗ Y) :
    e ∈ (MarkedSSet.ofEdges (X ⊗ Y)
        {e | InertEdge p (e ≫ fst X Y) ∧ InertEdge q (e ≫ snd X Y)}).marked ↔
      e ≫ fst X Y ∈ (naturalPreoperad p).obj.left.marked ∧
        e ≫ lift (snd X Y) (fst X Y ≫ p) ∈ (constantFamily q).marked := by
  have h (e : (Δ[1] : SSet.{u}) ⟶ X ⊗ Y) :
      InertEdge p (e ≫ fst X Y) ∧ InertEdge q (e ≫ snd X Y) ↔
        e ≫ fst X Y ∈ (naturalPreoperad p).obj.left.marked ∧
          e ≫ lift (snd X Y) (fst X Y ≫ p) ∈ (constantFamily q).marked := by
    rw [marked_naturalPreoperad, mem_constantFamily_marked_iff, Category.assoc, Category.assoc,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
    refine and_congr_right fun h₁ ↦ ⟨fun h₂ ↦ ⟨h₂, ?_⟩, And.left⟩
    rw [← Category.assoc]
    exact h₁.1
  refine ⟨?_, fun h' ↦ .inl ((h e).2 h')⟩
  rintro (h' | ⟨x, rfl⟩)
  · exact (h e).1 h'
  · rw [SSet.const_comp, SSet.const_comp]
    exact ⟨MarkedSSet.const_mem _ _, MarkedSSet.const_mem _ _⟩

/-- Higher Algebra, Theorem 2.4.4.3. The map from the product of two ∞-operads to their wreath
product is a weak equivalence of ∞-preoperads. -/
public theorem wreathProductWeakEquivalence : HASpec.wreathProductWeakEquivalence.{u} := by
  intro Φ hΦ X Y _ _ p q hp hq k repeatY χ target source
  let S : BlockSum Φ := blockSum hΦ
  have hχ : χ ≫ pullback.fst _ _ = fst X Y := pullback.lift_fst _ _ _
  have hχ' : χ ≫ pullback.snd _ _ = lift (snd X Y) (fst X Y ≫ p) ≫ constant Y :=
    (pullback.lift_snd _ _ _).trans (repeat_eq_constant p)
  -- the maps to the families of constant and of arbitrary diagrams
  let b : source.left ⟶ constantFamily q :=
    ⟨lift (snd X Y) (fst X Y ≫ p), fun {e} he ↦ ((mem_product_iff p q e).1 he).2⟩
  let b' : target.left ⟶ inertFamily q :=
    ⟨pullback.snd _ _, fun {e} he ↦ ((mem_wreath_iff p q e).1 he).2⟩
  have hs : source.hom.hom = (b ≫ constantFamilyMap q ≫ inertFamilySum q S).hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hχ').trans (Category.assoc _ _ _))
  have hsource : ∀ e ∈ source.left.marked, e ≫ source.hom.hom ∈ inertEdges := fun e he ↦
    Set.mem_of_eq_of_mem (congrArg (e ≫ ·) hs)
      ((b ≫ constantFamilyMap q ≫ inertFamilySum q S).map_mem he)
  have htarget : ∀ e ∈ target.left.marked, e ≫ target.hom.hom ∈ inertEdges := fun e he ↦
    (b' ≫ inertFamilySum q S).map_mem he
  have hχm {e : (Δ[1] : SSet.{u}) ⟶ X ⊗ Y} (he : e ∈ source.left.marked) :
      e ≫ χ ∈ target.left.marked := by
    have h := (mem_product_iff p q e).1 he
    exact (mem_wreath_iff p q _).2
      ⟨Set.mem_of_eq_of_mem ((Category.assoc _ _ _).trans (congrArg (e ≫ ·) hχ)) h.1,
        Set.mem_of_eq_of_mem ((Category.assoc _ _ _).trans ((congrArg (e ≫ ·) hχ').trans
          (Category.assoc _ _ _).symm)) ((constantFamilyMap q).map_mem h.2)⟩
  let f : source ⟶ target := Over.homMk ⟨χ, hχm⟩ (MarkedSSet.hom_ext rfl)
  refine ⟨hsource, htarget, f, rfl, fun O _ s hO ↦ ?_⟩
  let A : MarkedOver inertEdges.{u} := ⟨source, hsource⟩
  let B : MarkedOver inertEdges.{u} := ⟨target, htarget⟩
  let m : A ⟶ B := ObjectProperty.homMk f
  let a : source.left ⟶ (naturalPreoperad p).obj.left :=
    ⟨fst X Y, fun {e} he ↦ ((mem_product_iff p q e).1 he).1⟩
  let a' : target.left ⟶ (naturalPreoperad p).obj.left :=
    ⟨pullback.fst _ _, fun {e} he ↦ ((mem_wreath_iff p q e).1 he).1⟩
  have sq : IsPullback a b ((MarkedOver.toOver inertBase).obj (naturalPreoperad p)).hom
      (constantFamilyProjection q) :=
    MarkedSSet.isPullback_of_marked_iff (isPullback_product p) (mem_product_iff p q)
  have sq' : IsPullback a' b' ((MarkedOver.toOver inertBase).obj (naturalPreoperad p)).hom
      (inertFamilyProjection q) :=
    MarkedSSet.isPullback_of_marked_iff (IsPullback.of_hasPullback p (family Y).hom)
      (mem_wreath_iff p q)
  have hA : ((MarkedOver.toOver inertBase).obj A).hom =
      b ≫ constantFamilyMap q ≫ inertFamilySum q S := MarkedSSet.hom_ext hs
  have h₁ : m.hom.left ≫ a' = a := MarkedSSet.hom_ext hχ
  have h₂ : m.hom.left ≫ b' = b ≫ constantFamilyMap q := MarkedSSet.hom_ext hχ'
  have H := simplicialGeometricWeakEquivalences_precomp_constant S hq
    (isMarkedOperad_naturalPreoperad hO) sq hA sq' rfl m h₁ h₂
  rwa [← HigherToposTheory.MarkedSSet.sharpSliceEnrichment_whiskerRight]

end HABook
