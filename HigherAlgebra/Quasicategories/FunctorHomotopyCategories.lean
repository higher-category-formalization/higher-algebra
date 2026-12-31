module

public import HigherToposTheory.Chapter1.NerveReconstruction
public import HigherToposTheory.Chapter5.AdjunctionUnitComparison
import HigherAlgebra.Nerve.DiagramArrows
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Quasicategories.NerveHomotopyCategory
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.DiscretePresheaves
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
import HigherToposTheory.Chapter7.ProductLeftExactInverse
-- The definition of `homotopyCategoryNerveComparison` is not exposed. The proof of
-- `homotopyCategoryNerveComparison_eq` unfolds it.
import all HigherToposTheory.Chapter1.NerveReconstruction
-- The definition of `SSet.homotopyCategoryFunctionSpaceComparison` is not exposed, and no public
-- lemma gives its values. The proofs below unfold it.
import all LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories

/-!
# The homotopy category of a functor quasicategory

Let `K` and `D` be simplicial sets. The comparison functor
`SSet.homotopyCategoryFunctionSpaceComparison K D` goes from the homotopy category of `Fun(K, D)` to
the category of functors from the homotopy category of `K` to that of `D`. We compute its values,
and we show that it is natural in `K` and in `D`.

A quasicategory `D` is the nerve of a category if the unit from `D` to the nerve of its homotopy
category is a categorical equivalence. We show that then the comparison functor is an equivalence
for every `K`, and that `Fun(K, D)` and all simplicial sets with a fully faithful functor to `D` are
also nerves of categories in this sense.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open SSet (Edge mapHomotopyCategory homotopyCategoryFunctionSpaceComparison)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u v w

namespace HigherAlgebra.Quasicategories

variable {K L D E T T' : SSet.{u}}

/-! ### Bifunctors on homotopy categories -/

/-- The bifunctor on homotopy categories given by a map out of a product. -/
private noncomputable def pairing (p : K ⊗ T ⟶ D) :
    T.HomotopyCategory ⥤ K.HomotopyCategory ⥤ D.HomotopyCategory :=
  (SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse ((SSet.truncation 2).obj K)
    ((SSet.truncation 2).obj T) ⋙
      (Functor.whiskeringRight _ _ _).obj (mapHomotopyCategory p)).flip

/-- Two bifunctors are isomorphic if they are isomorphic on vertices, naturally in the edges. -/
private noncomputable def pairingExt {B : Type*} [Category* B]
    (F G : T.HomotopyCategory ⥤ K.HomotopyCategory ⥤ B)
    (i : ∀ (t : T _⦋0⦌) (k : K _⦋0⦌), (F.obj (mk t)).obj (mk k) ≅ (G.obj (mk t)).obj (mk k))
    (h₁ : ∀ t (k k' : K _⦋0⦌) (e : Edge k k'), (F.obj (mk t)).map (homMk e) ≫ (i t k').hom =
      (i t k).hom ≫ (G.obj (mk t)).map (homMk e))
    (h₂ : ∀ k (t t' : T _⦋0⦌) (e : Edge t t'), (F.map (homMk e)).app (mk k) ≫ (i t' k).hom =
      (i t k).hom ≫ (G.map (homMk e)).app (mk k)) : F ≅ G :=
  SSet.Truncated.HomotopyCategory.mkNatIso (V := (SSet.truncation 2).obj T)
    (fun t => SSet.Truncated.HomotopyCategory.mkNatIso (V := (SSet.truncation 2).obj K)
      (fun k => i t k) fun k k' e => h₁ t k k' (.ofTruncated e))
    (fun t t' e => by
      ext k
      obtain ⟨k, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective k
      exact h₂ k t t' (.ofTruncated e))

private theorem comp_id_eq_id_comp {B : Type*} [Category* B] {X Y : B} {f g : X ⟶ Y} (h : f = g) :
    f ≫ 𝟙 Y = 𝟙 X ≫ g :=
  (Category.comp_id f).trans (h.trans (Category.id_comp g).symm)

private noncomputable def pairingLeft (i : L ⟶ K) (p : K ⊗ T ⟶ D) :
    pairing p ⋙ (Functor.whiskeringLeft _ _ _).obj (mapHomotopyCategory i) ≅
      pairing ((i ▷ T) ≫ p) :=
  pairingExt _ _ (fun _ _ => Iso.refl _) (fun _ _ _ _ => comp_id_eq_id_comp rfl) fun k _ _ e =>
    comp_id_eq_id_comp (congrArg homMk (Edge.ext
      (congrArg (fun z => p.app (op ⦋1⦌) (z, e.edge)) (SSet.σ_naturality_apply i 0 k).symm)))

private noncomputable def pairingRight (i : T' ⟶ T) (p : K ⊗ T ⟶ D) :
    mapHomotopyCategory i ⋙ pairing p ≅ pairing ((K ◁ i) ≫ p) :=
  pairingExt _ _ (fun _ _ => Iso.refl _) (fun t _ _ e =>
    comp_id_eq_id_comp (congrArg homMk (Edge.ext
      (congrArg (fun z => p.app (op ⦋1⦌) (e.edge, z)) (SSet.σ_naturality_apply i 0 t).symm))))
    fun _ _ _ _ => comp_id_eq_id_comp rfl

private noncomputable def pairingPost (p : K ⊗ T ⟶ D) (g : D ⟶ E) :
    pairing p ⋙ (Functor.whiskeringRight _ _ _).obj (mapHomotopyCategory g) ≅ pairing (p ≫ g) :=
  pairingExt _ _ (fun _ _ => Iso.refl _) (fun _ _ _ _ => comp_id_eq_id_comp rfl)
    fun _ _ _ _ => comp_id_eq_id_comp rfl

private theorem nonempty_pairing_obj_iso (p : K ⊗ T ⟶ D) (t : T _⦋0⦌) :
    Nonempty ((pairing p).obj (mk t) ≅ mapHomotopyCategory (lift (𝟙 K) (SSet.const t) ≫ p)) := by
  have hc {n : ℕ} (x : K _⦋n⦌) : (SSet.const t : K ⟶ T).app (op ⦋n⦌) x =
      T.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op t := rfl
  have h (k : K _⦋0⦌) :
      p.app (op ⦋0⦌) (k, t) = (lift (𝟙 K) (SSet.const t) ≫ p).app (op ⦋0⦌) k :=
    congrArg (p.app (op ⦋0⦌)) (Prod.ext rfl ((hc k).trans (by simp)).symm)
  refine ⟨SSet.Truncated.HomotopyCategory.mkNatIso (V := (SSet.truncation 2).obj K)
    (fun k => eqToIso (congrArg mk (h k))) fun k k' e => ?_⟩
  let e₁ : D.Edge (p.app (op ⦋0⦌) (k, t)) (p.app (op ⦋0⦌) (k', t)) :=
    (Edge.ofTruncated ((SSet.Truncated.Edge.tensor e
      (SSet.Truncated.Edge.id (X := (SSet.truncation 2).obj T) t)))).map p
  refine Represents.comp_eqToHom (a := SSet.yonedaEquiv.symm e₁.edge) ⟨e₁, rfl, rfl⟩
    ⟨(Edge.ofTruncated e).map (lift (𝟙 K) (SSet.const t) ≫ p), congrArg _ ?_, rfl⟩
      (congrArg mk (h k)) (congrArg mk (h k'))
  exact congrArg (p.app (op ⦋1⦌)) (Prod.ext rfl ((hc e.edge).trans
    (congrArg (fun f ↦ T.map (Quiver.Hom.op f) t)
      (SimplexCategory.isTerminalZero.hom_ext _ (SimplexCategory.σ 0)))))

/-! ### Values and naturality of the comparison functor -/

/-- The comparison functor sends a map `f` to the functor on homotopy categories given by `f`. -/
theorem nonempty_functionSpaceComparison_obj_iso (f : K ⟶ D) :
    Nonempty ((homotopyCategoryFunctionSpaceComparison K D).obj (functorHomotopyObj f) ≅
      mapHomotopyCategory f) := by
  obtain ⟨i⟩ := nonempty_pairing_obj_iso ((ihom.ev K).app D) (SSet.functionSpaceVertexEquiv K D f)
  rw [lift_const_comp_ihom_ev, ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    Equiv.apply_symm_apply] at i
  exact ⟨i⟩

/-- The comparison functor is natural in the source. -/
noncomputable def functionSpaceComparisonPre (D : SSet.{u}) (i : L ⟶ K) :
    homotopyCategoryFunctionSpaceComparison K D ⋙
        (Functor.whiskeringLeft _ _ _).obj (mapHomotopyCategory i) ≅
      mapHomotopyCategory ((pre i).app D) ⋙ homotopyCategoryFunctionSpaceComparison L D :=
  pairingLeft i _ ≪≫ eqToIso (congrArg pairing (id_tensor_pre_app_comp_ev i D).symm) ≪≫
    (pairingRight _ _).symm

/-- The comparison functor is natural in the target. -/
noncomputable def functionSpaceComparisonPost (K : SSet.{u}) (g : D ⟶ E) :
    homotopyCategoryFunctionSpaceComparison K D ⋙
        (Functor.whiskeringRight _ _ _).obj (mapHomotopyCategory g) ≅
      mapHomotopyCategory ((ihom K).map g) ⋙ homotopyCategoryFunctionSpaceComparison K E :=
  pairingPost _ g ≪≫ eqToIso (congrArg pairing ((ihom.ev K).naturality g).symm) ≪≫
    (pairingRight _ _).symm

/-! ### Nerves of categories -/

section Nerve

variable {A B : Type w} [SmallCategory A] [SmallCategory B]

/-- The evaluation of functors on nerves. -/
private def nerveEvaluation (A B : Type w) [SmallCategory A] [SmallCategory B] :
    nerve A ⊗ nerve (A ⥤ B) ⟶ nerve B where
  app _ := ↾fun x ↦ x.1.prod' x.2 ⋙ ordinaryDiagramEvaluation A B
  naturality _ _ _ := rfl

private theorem uncurry_nerveFunctorCategoryComparison_eq :
    uncurry (nerveFunctorCategoryComparison A B) = nerveEvaluation A B := by
  rw [uncurry_nerveFunctorCategoryComparison]
  ext n x
  exact congrArg (fun F ↦ F ⋙ ordinaryDiagramEvaluation A B)
    (nerveProdComparison_app A (A ⥤ B) n x)

private theorem homEquiv_nerveEvaluation_left (t : (nerve (A ⥤ B)) _⦋0⦌) {k k' : (nerve A) _⦋0⦌}
    (e : (nerve A).Edge k k') (e' : (nerve B).Edge ((nerveEvaluation A B).app (op ⦋0⦌) (k, t))
      ((nerveEvaluation A B).app (op ⦋0⦌) (k', t)))
    (h : e'.edge = (nerveEvaluation A B).app (op ⦋1⦌) (e.edge, (nerve (A ⥤ B)).σ 0 t)) :
    nerve.homEquiv e' = (nerveEquiv t).map (nerve.homEquiv e) := by
  obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective k
  obtain ⟨k', rfl⟩ := nerveEquiv.symm.surjective k'
  obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective t
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  change eqToHom _ ≫ e'.edge.hom ≫ eqToHom _ = _
  rw [show e'.edge.hom = _ from Functor.congr_hom h _, nerve.homEquiv_edgeMk]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  change 𝟙 _ ≫ (t.map f ≫ (𝟙 t : t ⟶ t).app _) ≫ 𝟙 _ = t.map f
  simp

private theorem homEquiv_nerveEvaluation_right (k : (nerve A) _⦋0⦌) {t t' : (nerve (A ⥤ B)) _⦋0⦌}
    (e : (nerve (A ⥤ B)).Edge t t') (e' : (nerve B).Edge
      ((nerveEvaluation A B).app (op ⦋0⦌) (k, t)) ((nerveEvaluation A B).app (op ⦋0⦌) (k, t')))
    (h : e'.edge = (nerveEvaluation A B).app (op ⦋1⦌) ((nerve A).σ 0 k, e.edge)) :
    nerve.homEquiv e' = (nerve.homEquiv e).app (nerveEquiv k) := by
  obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective k
  obtain ⟨t', rfl⟩ := nerveEquiv.symm.surjective t'
  obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective t
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  change eqToHom _ ≫ e'.edge.hom ≫ eqToHom _ = _
  rw [show e'.edge.hom = _ from Functor.congr_hom h _, nerve.homEquiv_edgeMk]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  change 𝟙 _ ≫ (t.map (𝟙 k) ≫ f.app _) ≫ 𝟙 _ = f.app k
  simp

private theorem isEquivalence_functionSpaceComparison_nerve (A B : Type w) [SmallCategory A]
    [SmallCategory B] :
    (homotopyCategoryFunctionSpaceComparison (nerve A) (nerve B)).IsEquivalence := by
  let i₁ : mapHomotopyCategory (nerveFunctorCategoryComparison A B) ⋙
      homotopyCategoryFunctionSpaceComparison (nerve A) (nerve B) ≅
        pairing (nerveEvaluation A B) :=
    pairingRight _ _ ≪≫ eqToIso (congrArg pairing
      ((uncurry_eq _).symm.trans uncurry_nerveFunctorCategoryComparison_eq))
  let i₂ : pairing (nerveEvaluation A B) ⋙
      (Functor.whiskeringRight _ _ _).obj (nerveHomotopyCategoryFunctor B) ≅
        nerveHomotopyCategoryFunctor (A ⥤ B) ⋙
          (Functor.whiskeringLeft _ _ _).obj (nerveHomotopyCategoryFunctor A) :=
    pairingExt _ _ (fun _ _ => Iso.refl _)
      (fun t k k' e => comp_id_eq_id_comp <|
        ((nerveHomotopyCategoryFunctor_map B _).trans
          (homEquiv_nerveEvaluation_left t e _ rfl)).trans
            (congrArg (nerveEquiv t).map (nerveHomotopyCategoryFunctor_map A e).symm))
      (fun k t t' e => comp_id_eq_id_comp <|
        ((nerveHomotopyCategoryFunctor_map B _).trans
          (homEquiv_nerveEvaluation_right k e _ rfl)).trans
            (congrArg (fun z => z.app (nerveEquiv k))
              (nerveHomotopyCategoryFunctor_map (A ⥤ B) e).symm))
  have hΦ : IsIso (nerveFunctorCategoryComparison A B) :=
    inferInstanceAs (IsIso (nerveFunctorCategoryIso A B).hom)
  have h₁ : (mapHomotopyCategory (nerveFunctorCategoryComparison A B)).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso _)
  have h₂ := Functor.isEquivalence_of_iso i₂.symm
  have h₃ : (pairing (nerveEvaluation A B)).IsEquivalence :=
    Functor.isEquivalence_of_comp_right _
      ((Functor.whiskeringRight _ _ _).obj (nerveHomotopyCategoryFunctor B))
  have h₄ := Functor.isEquivalence_of_iso i₁.symm
  exact Functor.isEquivalence_of_comp_left
    (mapHomotopyCategory (nerveFunctorCategoryComparison A B)) _

end Nerve

/-- The unit to the nerve of the homotopy category is an equivalence on homotopy categories. -/
private theorem isEquivalence_mapHomotopyCategory_nerveAdjunction_unit (K : SSet.{u}) :
    (mapHomotopyCategory (nerveAdjunction.unit.app K)).IsEquivalence := by
  have h₀ : IsIso (nerveAdjunction.counit.app (SSet.hoFunctor.obj K)) :=
    (nerveFunctorCompHoFunctorIso.app (SSet.hoFunctor.obj K)).isIso_hom
  have : IsIso (SSet.hoFunctor.map (nerveAdjunction.unit.app K)) :=
    @isIso_of_comp_hom_eq_id _ _ _ _ _ h₀ _ (nerveAdjunction.left_triangle_components K)
  exact (Cat.equivOfIso (asIso (SSet.hoFunctor.map (nerveAdjunction.unit.app K))))
    |>.isEquivalence_functor

/-- The unit to the nerve of the homotopy category. -/
private noncomputable abbrev toNerve (K : SSet.{u}) : K ⟶ nerve K.HomotopyCategory :=
  nerveAdjunction.unit.app K

/-- If `D` is equivalent to the nerve of its homotopy category, then the homotopy category of
`Fun(K, D)` is the category of functors between the homotopy categories. -/
theorem isEquivalence_functionSpaceComparison [D.Quasicategory] (K : SSet.{u})
    (hD : SSet.categoricalEquivalences (nerveAdjunction.unit.app D)) :
    (homotopyCategoryFunctionSpaceComparison K D).IsEquivalence := by
  let N := nerve D.HomotopyCategory
  replace hD : SSet.categoricalEquivalences (toNerve D) := hD
  have h₀ : (mapHomotopyCategory (toNerve K)).IsEquivalence :=
    isEquivalence_mapHomotopyCategory_nerveAdjunction_unit K
  have h₁ : (mapHomotopyCategory (toNerve D)).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hD
  have h₂ : (mapHomotopyCategory ((ihom K).map (toNerve D))).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences (hD.ihom_map K)
  have h₃ : IsIso ((pre (toNerve K)).app N) :=
    isIso_pre_nerveAdjunction_unit K D.HomotopyCategory
  have h₄ : (mapHomotopyCategory ((pre (toNerve K)).app N)).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso _)
  have h₅ : (homotopyCategoryFunctionSpaceComparison (nerve K.HomotopyCategory) N).IsEquivalence :=
    isEquivalence_functionSpaceComparison_nerve K.HomotopyCategory D.HomotopyCategory
  have h₆ := Functor.isEquivalence_of_iso
    (functionSpaceComparisonPre N (toNerve K))
  have h₇ : (homotopyCategoryFunctionSpaceComparison K N).IsEquivalence :=
    Functor.isEquivalence_of_comp_left
      (mapHomotopyCategory ((pre (toNerve K)).app N)) _
  have h₈ := Functor.isEquivalence_of_iso
    (functionSpaceComparisonPost K (toNerve D)).symm
  exact Functor.isEquivalence_of_comp_right _
    ((Functor.whiskeringRight K.HomotopyCategory _ _).obj
      (mapHomotopyCategory (toNerve D)))

/-- Let `D` be equivalent to the nerve of its homotopy category. Then every simplicial set with a
fully faithful functor to `D` is equivalent to the nerve of its homotopy category. -/
theorem categoricalEquivalences_nerveAdjunction_unit_of_isFullyFaithful [D.Quasicategory]
    {f : E ⟶ D} (hf : SimplicialMap.IsFullyFaithful f)
    (hD : SSet.categoricalEquivalences (nerveAdjunction.unit.app D)) :
    SSet.categoricalEquivalences (nerveAdjunction.unit.app E) := by
  obtain ⟨h⟩ := hf.ordinary
  have := h.full
  have := h.faithful
  have h₁ : SimplicialMap.IsFullyFaithful
      (toNerve E ≫ nerveMap (mapHomotopyCategory f)) := by
    have : f ≫ toNerve D =
        toNerve E ≫ nerveMap (mapHomotopyCategory f) :=
      nerveAdjunction.unit.naturality f
    rw [← this]
    exact hf.comp (categoricalEquivalences.fullyFaithful (e := toNerve D) hD)
  exact categoricalEquivalences_of_isFullyFaithful
    (.of_comp h₁ (isFullyFaithful_nerveMap_iff.2 ⟨inferInstance, inferInstance⟩))
    (isEquivalence_mapHomotopyCategory_nerveAdjunction_unit E).essSurj

/-- If `D` is equivalent to the nerve of its homotopy category, then so is `Fun(K, D)`. -/
theorem categoricalEquivalences_nerveAdjunction_unit_ihom [D.Quasicategory] (K : SSet.{u})
    (hD : SSet.categoricalEquivalences (nerveAdjunction.unit.app D)) :
    SSet.categoricalEquivalences (nerveAdjunction.unit.app ((ihom K).obj D)) := by
  let N := nerve D.HomotopyCategory
  replace hD : SSet.categoricalEquivalences (toNerve D) := hD
  have h₃ : IsIso ((pre (toNerve K)).app N) :=
    isIso_pre_nerveAdjunction_unit K D.HomotopyCategory
  have h : SSet.categoricalEquivalences ((ihom K).map (toNerve D) ≫
      inv ((pre (toNerve K)).app N) ≫ (nerveFunctorCategoryIso _ _).inv) :=
    SSet.categoricalEquivalences.comp_mem _ _ (hD.ihom_map K)
      (SSet.categoricalEquivalences.of_isIso _)
  have hN : IsIso (nerveAdjunction.unit.app
      (nerve (K.HomotopyCategory ⥤ D.HomotopyCategory))) :=
    inferInstanceAs (IsIso (nerveAdjunction.unit.app (nerveFunctor.obj (Cat.of _))))
  exact categoricalEquivalences_nerveAdjunction_unit_of_isFullyFaithful
    (categoricalEquivalences.fullyFaithful h) (SSet.categoricalEquivalences.of_isIso _)

/-- The canonical map from `K` to the nerve of its homotopy category is the unit of the adjunction
between the homotopy category and the nerve. -/
theorem homotopyCategoryNerveComparison_eq (K : SSet.{u}) :
    homotopyCategoryNerveComparison K = nerveAdjunction.unit.app K := by
  rfl

/-- Let `T` be a functor from the homotopy category of `E` to a category `B`. The functor from `E`
to the nerve of `B` that is given by `T` is a categorical equivalence if and only if `E` is
equivalent to the nerve of its homotopy category and `T` is an equivalence of categories. -/
theorem categoricalEquivalences_nerveComparison_comp_nerveMap_iff [E.Quasicategory] {B : Type u}
    [SmallCategory B] (T : E.HomotopyCategory ⥤ B) :
    SSet.categoricalEquivalences (homotopyCategoryNerveComparison E ≫ nerveMap T) ↔
      SSet.categoricalEquivalences (homotopyCategoryNerveComparison E) ∧ T.IsEquivalence := by
  refine ⟨fun h ↦ ?_, fun ⟨h, _⟩ ↦
    SSet.categoricalEquivalences.comp_mem _ _ h (categoricalEquivalences_nerveMap T)⟩
  suffices hT : T.IsEquivalence from
    ⟨SSet.categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences_nerveMap T) h, hT⟩
  have h₁ : (mapHomotopyCategory (homotopyCategoryNerveComparison E)).IsEquivalence :=
    isEquivalence_mapHomotopyCategory_nerveAdjunction_unit E
  have h₂ := SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences h
  have h₃ : (mapHomotopyCategory (homotopyCategoryNerveComparison E) ⋙
      mapHomotopyCategory (nerveMap T)).IsEquivalence :=
    mapHomotopyCategory_comp_eq_comp _ (nerveMap T) ▸ h₂
  have h₄ : (mapHomotopyCategory (nerveMap T)).IsEquivalence :=
    Functor.isEquivalence_of_comp_left (mapHomotopyCategory (homotopyCategoryNerveComparison E)) _
  let ε (X : Type u) [SmallCategory X] : (nerve X).HomotopyCategory ⥤ X :=
    (nerveFunctorCompHoFunctorIso.hom.app (Cat.of X)).toFunctor
  have hε (X : Type u) [SmallCategory X] : (ε X).IsEquivalence :=
    (Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of X))).isEquivalence_functor
  have e : mapHomotopyCategory (nerveMap T) ⋙ ε B = ε E.HomotopyCategory ⋙ T :=
    congrArg (·.toFunctor) (nerveFunctorCompHoFunctorIso.hom.naturality T.toCatHom)
  have h₅ : (ε E.HomotopyCategory ⋙ T).IsEquivalence :=
    e ▸ (inferInstance : (mapHomotopyCategory (nerveMap T) ⋙ ε B).IsEquivalence)
  exact Functor.isEquivalence_of_comp_left (ε E.HomotopyCategory) T

end HigherAlgebra.Quasicategories
