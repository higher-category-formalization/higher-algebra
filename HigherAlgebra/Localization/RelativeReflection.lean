module

public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherAlgebra.Localization.CocartesianFibration
import HigherAlgebra.Localization.LocalizationUnits
import HigherAlgebra.Localization.ProductTests
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategory.CocartesianHomotopies
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.LocalizationHorns
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter6.ColimitCompletion.Relations
import HigherToposTheory.Chapter6.LocalizationIntersection
import HigherToposTheory.Chapter6.TruncationFiniteProducts
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import LeanFormalizations.Quasicategories.CocartesianBaseChange
-- The map of `simplicialHomotopyOfCylinder` has no public description, so its definition is
-- unfolded.
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Reflections over a base

Let `p : X ⟶ O` be a coCartesian fibration of quasicategories and `P` a property of the objects
of `X` that is closed under isomorphisms. Suppose that every object of `X` has a localization
morphism for `P` whose image in `O` is invertible. Then the full subcategory on `P` has a reflector
that is a functor over `O`, and its unit lies over the identity of `p` (`exists_reflection_over`).
For this, a reflector and its unit are corrected by a transformation with invertible components
that lifts a transformation of functors to `O` (`exists_homotopy_over_of_isIso_map`).

A reflector over `O` preserves coCartesian edges (`isCocartesianEdge_comp_reflector_over`), and the
full subcategory is a coCartesian fibration over `O`
(`isCocartesianFibration_fullSubcategory_over`). If the localization morphisms for a localization
functor `L` of a fiber are localization morphisms for `P` in `X`, then a reflector over `O`
restricts to `L` on the fiber (`areHomotopic_restriction`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory
open HigherToposTheory.ColimitCompletion (edgeSource_yonedaEquiv_symm edgeTarget_yonedaEquiv_symm)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

open Quasicategory

/-! ### Correction of the image in the base -/

section

variable {K X O : SSet.{u}} {p : X ⟶ O}

/-- Two cylinders over the outer faces of a triangle of functors into the base of an inner fibration
are two faces of a triangle over it. -/
private theorem exists_triangle_over [InnerFibration p] (T₀ : K ⊗ (Δ[2] : SSet.{u}) ⟶ O)
    (A B : K ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (h : (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ A = (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ B)
    (hA : A ≫ p = (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ T₀)
    (hB : B ≫ p = (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ T₀) :
    ∃ T : K ⊗ (Δ[2] : SSet.{u}) ⟶ X, T ≫ p = T₀ ∧
      (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ T = A ∧ (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ T = B := by
  let P := horn₂₁.isPushout.map (tensorLeft K)
  let H := P.desc A B h
  have h₂ : (K ◁ horn₂₁.ι₀₁) ≫ H = A := P.inl_desc _ _ _
  have h₀ : (K ◁ horn₂₁.ι₁₂) ≫ H = B := P.inr_desc _ _ _
  have e₂ : (K ◁ horn₂₁.ι₀₁.{u}) ≫ (K ◁ (horn 2 1).ι) = K ◁ stdSimplex.δ (2 : Fin 3) := by
    rw [← MonoidalCategory.whiskerLeft_comp]
    simp
  have e₀ : (K ◁ horn₂₁.ι₁₂.{u}) ≫ (K ◁ (horn 2 1).ι) = K ◁ stdSimplex.δ (0 : Fin 3) := by
    rw [← MonoidalCategory.whiskerLeft_comp]
    simp
  have sq : CommSq H (K ◁ (horn.{u} 2 1).ι) p T₀ := ⟨by
    apply P.hom_ext
    · change (K ◁ horn₂₁.ι₀₁) ≫ H ≫ p = (K ◁ horn₂₁.ι₀₁) ≫ _
      rw [reassoc_of% h₂, reassoc_of% e₂, hA]
    · change (K ◁ horn₂₁.ι₁₂) ≫ H ≫ p = (K ◁ horn₂₁.ι₁₂) ≫ _
      rw [reassoc_of% h₀, reassoc_of% e₀, hB]⟩
  obtain ⟨l⟩ := ((((innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide)
    (by decide)).whiskerLeft K) p (mem_innerFibrations p)).sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_right, by rw [← e₂, Category.assoc, l.fac_left, h₂],
    by rw [← e₀, Category.assoc, l.fac_left, h₀]⟩

/-- A cylinder with invertible edges is a face of a triangle of functors whose long edge is constant
and whose other face has invertible edges. -/
private theorem exists_triangle_of_isEquivalenceEdge [O.Quasicategory]
    (A : K ⊗ (Δ[1] : SSet.{u}) ⟶ O)
    (hA : ∀ k : K _⦋0⦌, HigherToposTheory.IsEquivalenceEdge (lift (SSet.const k) (𝟙 _) ≫ A)) :
    ∃ T : K ⊗ (Δ[2] : SSet.{u}) ⟶ O, (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ T = A ∧
      (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ T = fst _ _ ≫ ι₀ ≫ A ∧
        ∀ k : K _⦋0⦌, HigherToposTheory.IsEquivalenceEdge
          (lift (SSet.const k) (𝟙 _) ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ T) := by
  have := (functorSimplicialSet_quasicategory K O : ((ihom K).obj O).Quasicategory)
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1
    ((isEquivalenceEdge_iff_pointwise (curry A)).2 fun k ↦ by rw [uncurry_curry]; exact hA k)
  have h : K ◁ ((stdSimplex.σ (0 : Fin 1) : (Δ[1] : SSet.{u}) ⟶ _) ≫ stdSimplex.δ (1 : Fin 2)) =
      fst _ _ ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, ι₀_snd,
        stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  refine ⟨uncurry (SSet.yonedaEquiv.symm I.homInvId.simplex), ?_, ?_, fun k ↦ ?_⟩
  · rw [← uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm, I.homInvId.d₂,
      Edge.mk'_edge, Equiv.symm_apply_apply, uncurry_curry]
  · rw [← uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm, I.homInvId.d₁]
    change uncurry (SSet.yonedaEquiv.symm (((ihom K).obj O).σ 0
      (((ihom K).obj O).δ 1 (SSet.yonedaEquiv (curry A))))) = _
    rw [← stdSimplex.σ_comp_yonedaEquiv_symm, ← stdSimplex.yonedaEquiv_δ_comp,
      Equiv.symm_apply_apply, ← Category.assoc, uncurry_natural_left, uncurry_curry, h,
      Category.assoc]
  · rw [← uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm, I.homInvId.d₀]
    exact (isEquivalenceEdge_iff_pointwise _).1 (isIso_homMk_of_edge_eq I.inv _
      (Equiv.apply_symm_apply _ _).symm ((isIso_homMk_iff_nonempty_invStruct _).2
        ⟨Edge.InvStruct.invStructInv I⟩)) k

private theorem whiskerLeft_δ_one (A : K ⊗ (Δ[1] : SSet.{u}) ⟶ X) :
    (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ A = fst _ _ ≫ ι₀ ≫ A := by
  rw [← Category.assoc (fst _ _)]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, ι₀_snd,
      stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const]

private theorem whiskerLeft_δ_zero (A : K ⊗ (Δ[1] : SSet.{u}) ⟶ X) :
    (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ A = fst _ _ ≫ ι₁ ≫ A := by
  rw [← Category.assoc (fst _ _)]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, ι₁_snd,
      stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const]

/-- The ends of the faces of a triangle of functors. -/
private theorem ends_faces (T : K ⊗ (Δ[2] : SSet.{u}) ⟶ X) :
    ι₀ ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ T = ι₀ ≫ (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ T ∧
      ι₁ ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ T = ι₁ ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ T ∧
      ι₀ ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ T = ι₁ ≫ (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ T := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ T) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, ι₀_snd_assoc,
      ι₁_snd_assoc, SSet.const_comp]
    exact congrArg SSet.const (stdSimplex.obj₀Equiv.injective rfl)

/-- Let `A : F ⟶ G` be a natural transformation of functors to the total space of a coCartesian
fibration `p` whose image in the base is invertible. Then `A` followed by some invertible natural
transformation `B : G ⟶ G'` is a natural transformation over the identity of `F ≫ p`. -/
theorem exists_homotopy_over_of_isIso_map [X.Quasicategory] [O.Quasicategory]
    (hp : IsCocartesianFibration p) {F G : K ⟶ X} (A : SSet.Homotopy F G)
    (hA : ∀ k, IsIso (homMk ((homEdge A k).map p))) :
    ∃ (G' : K ⟶ X) (B : SSet.Homotopy G G') (C : SSet.Homotopy F G'),
      C.h ≫ p = fst _ _ ≫ F ≫ p ∧ (∀ k, IsIso (homMk (homEdge B k))) ∧
        ∀ k, homMk (homEdge A k) ≫ homMk (homEdge B k) = homMk (homEdge C k) := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  obtain ⟨T₀, h₂, h₁, h₀⟩ := exists_triangle_of_isEquivalenceEdge (A.h ≫ p) fun k ↦ by
    refine isIso_homMk_of_edge_eq _ _ ?_ (hA k)
    rw [← Category.assoc, ← homEdge_yoneda, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    rfl
  let b := (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ T₀
  obtain ⟨G', B, hB, hB'⟩ := exists_homotopy_isCocartesianEdge hp G b
    ((congrArg (· ≫ p) A.h₁).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (ι₁ ≫ ·) h₂.symm).trans (ends_faces T₀).2.2.symm)))
  obtain ⟨T, hT, hT₂, hT₀⟩ := exists_triangle_over (p := p) T₀ A.h B.h
    (by rw [whiskerLeft_δ_zero, whiskerLeft_δ_one, A.h₁, B.h₀]) h₂.symm hB
  let C := simplicialHomotopyOfCylinder ((K ◁ stdSimplex.δ (1 : Fin 3)) ≫ T) (f := F) (g := G')
    ((ends_faces T).1.trans (by rw [hT₂, A.h₀])) ((ends_faces T).2.1.trans (by rw [hT₀, B.h₁]))
  refine ⟨G', B, C, ?_, fun k ↦ ?_, fun k ↦ HomotopyCategory.homMk_comp_homMk
    (simplicialHomotopy_components_compStruct k T A B C hT₂ hT₀ rfl)⟩
  · change ((K ◁ stdSimplex.δ (1 : Fin 3)) ≫ T) ≫ p = _
    rw [Category.assoc, hT, h₁, ← Category.assoc ι₀, A.h₀]
  · refine (isIso_homMk_iff_nonempty_invStruct _).2
      (nonempty_invStruct_of_isCocartesianEdge (p := p) _ (hB' k)
        ((isIso_homMk_iff_nonempty_invStruct _).1 (isIso_homMk_of_edge_eq _ _ ?_ (h₀ k))))
    rw [Edge.mk'_edge, show (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ T₀ = B.h ≫ p from hB.symm,
      ← Category.assoc, ← homEdge_yoneda, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    rfl

end

/-! ### Reflections over the base -/

section

variable {X O : SSet.{u}} [X.Quasicategory] {P : ObjectProperty X.HomotopyCategory}

variable [O.Quasicategory] {p : X ⟶ O}

/-- Let `p : X ⟶ O` be a coCartesian fibration of quasicategories. If every object of `X` has a
localization morphism for `P` whose image in `O` is invertible, then the full subcategory on `P` has
a reflector over `O` with a unit over the identity of `p`. -/
theorem exists_reflection_over [P.IsClosedUnderIsomorphisms] (hp : IsCocartesianFibration p)
    (h : ∀ x : X _⦋0⦌, ∃ (y : X _⦋0⦌) (e : Edge x y),
      IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge) ∧ IsIso (homMk (e.map p))) :
    ∃ (F : X ⟶ (fullSubcategory X P : SSet.{u}))
      (α : AdjunctionUnitTransformation F (fullSubcategory X P).ι),
      F ≫ (fullSubcategory X P).ι ≫ p = p ∧ α.h ≫ p = fst _ _ ≫ p ∧ α.IsUnit := by
  obtain ⟨L, hL⟩ := (isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism P).2
    fun x ↦ by
      obtain ⟨y, e, he, _⟩ := h x
      exact ⟨_, edgeSource_yonedaEquiv_symm e, he⟩
  have : (fullSubcategory X P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨β, hβ⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
  have hβ' := (isUnit_iff_forall_isLocalizationMorphism β).1 hβ
  obtain ⟨G, B, C, hC, hB, hBC⟩ := exists_homotopy_over_of_isIso_map hp β fun x ↦ by
    obtain ⟨y, e, he, he'⟩ := h x
    obtain ⟨g, hg, hg'⟩ := he.exists_isIso_comp (hβ' x)
    have h' : IsIso ((mapHomotopyCategory p).map (homMk e) ≫
        (mapHomotopyCategory p).map (homMk g)) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ he' inferInstance
    rw [← Functor.map_comp, hg'] at h'
    exact h'
  have hG (x : X _⦋0⦌) : P (HomotopyCategory.mk (G.app (op ⦋0⦌) x)) :=
    @ObjectProperty.prop_of_isIso _ _ P _ _ _ _ (hB x)
      ((mem_fullSubcategory_obj_zero P _).1 (L.app (op ⦋0⦌) x).property)
  let F := Subcomplex.lift G (range_le_fullSubcategory_of_vertices P G hG)
  have hF : F ≫ (fullSubcategory X P).ι = G := Subcomplex.lift_ι _ _
  let α : AdjunctionUnitTransformation F (fullSubcategory X P).ι :=
    simplicialHomotopyOfCylinder C.h C.h₀ (C.h₁.trans hF.symm)
  refine ⟨F, α, ?_, ?_, (isUnit_iff_forall_isLocalizationMorphism α).2 fun x ↦ ?_⟩
  · have h₁ := congrArg (ι₁ ≫ ·) hC
    rw [← Category.assoc, C.h₁, ← Category.assoc, ι₁_fst, Category.id_comp,
      Category.id_comp] at h₁
    rw [← Category.assoc, hF, h₁]
  · exact hC.trans (by rw [Category.id_comp])
  · exact (hβ' x).of_comp_isIso (hm := hB x) inferInstance _ (hBC x)

omit [O.Quasicategory] in
/-- A map to `O` factors through the full subcategory on all objects, and it is a pullback of the
factorization. -/
private theorem exists_isPullback_top {Y : SSet.{u}} (q : Y ⟶ O) :
    ∃ (q' : Y ⟶ (fullSubcategory O ⊤ : SSet.{u})) (g : O ⟶ (fullSubcategory O ⊤ : SSet.{u})),
      q' ≫ (fullSubcategory O ⊤).ι = q ∧ IsPullback (𝟙 Y) q q' g := by
  let g : O ⟶ (fullSubcategory O ⊤ : SSet.{u}) :=
    Subcomplex.lift (𝟙 O) (range_le_fullSubcategory_of_vertices ⊤ (𝟙 O) fun _ ↦ trivial)
  have hg : g ≫ (fullSubcategory O ⊤).ι = 𝟙 O := Subcomplex.lift_ι _ _
  have : IsIso g := ⟨(fullSubcategory O ⊤).ι, hg, by
    rw [← cancel_mono (fullSubcategory O ⊤).ι, Category.assoc, hg, Category.comp_id,
      Category.id_comp]⟩
  exact ⟨q ≫ g, g, by rw [Category.assoc, hg, Category.comp_id],
    IsPullback.of_horiz_isIso ⟨Category.id_comp _⟩⟩

variable {F : X ⟶ (fullSubcategory X P : SSet.{u})} [P.IsClosedUnderIsomorphisms]

/-- A functor over `O` that is left adjoint to the inclusion of a full subcategory inverts in `O`
every edge inverted by the objects of the subcategory. -/
private theorem comp_mem_arrowsInvertedBy_top
    (hF : IsQuasicategoryLeftAdjoint F (fullSubcategory X P).ι)
    (hFp : F ≫ (fullSubcategory X P).ι ≫ p = p) {f : (Δ[1] : SSet.{u}) ⟶ X}
    (hf : f ∈ arrowsInvertedBy P) :
    f ≫ p ∈ arrowsInvertedBy (⊤ : ObjectProperty O.HomotopyCategory) := by
  have hL := isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory hF
  have hP := essentialImageProperty_of_leftAdjoint_fullSubcategory hF
  have h := UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor
    ((isEquivalenceEdge_iff_invertedBy_essentialImage hL f).2 (hP.symm ▸ hf)) p
  rw [Category.assoc, Category.assoc, hFp] at h
  exact mem_arrowsInvertedBy_of_isEquivalenceEdge _ h

/-- Let `p : X ⟶ O` be an inner fibration of quasicategories. A reflector over `O` onto a full
subcategory preserves coCartesian edges. -/
theorem isCocartesianEdge_comp_reflector_over [InnerFibration p]
    (hF : IsQuasicategoryLeftAdjoint F (fullSubcategory X P).ι)
    (hFp : F ≫ (fullSubcategory X P).ι ≫ p = p) {e : (Δ[1] : SSet.{u}) ⟶ X}
    (he : IsCocartesianEdge p e) : IsCocartesianEdge ((fullSubcategory X P).ι ≫ p) (e ≫ F) := by
  obtain ⟨q, g, hq, hg⟩ := exists_isPullback_top ((fullSubcategory X P).ι ≫ p)
  refine isCocartesianEdge_of_isPullback hg _ ?_
  rw [Category.comp_id]
  exact isCocartesianEdge_comp_reflector hF hq
    (fun f hf ↦ comp_mem_arrowsInvertedBy_top hF hFp hf) he

/-- Let `p : X ⟶ O` be a coCartesian fibration of quasicategories. If a full subcategory of `X` that
is closed under equivalences has a reflector over `O`, then it is a coCartesian fibration
over `O`. -/
theorem isCocartesianFibration_fullSubcategory_over
    (hp : IsCocartesianFibration p) (hF : IsQuasicategoryLeftAdjoint F (fullSubcategory X P).ι)
    (hFp : F ≫ (fullSubcategory X P).ι ≫ p = p) :
    IsCocartesianFibration ((fullSubcategory X P).ι ≫ p) := by
  obtain ⟨q, g, hq, hg⟩ := exists_isPullback_top ((fullSubcategory X P).ι ≫ p)
  exact (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback hg
      ((isCocartesianFibration_iff_shared q).1 (isCocartesianFibration_fullSubcategory hp hF hq
        fun f hf ↦ comp_mem_arrowsInvertedBy_top hF hFp hf)))

/-! ### Restriction to a fiber -/

omit [P.IsClosedUnderIsomorphisms] in
/-- An edge of a fiber is invertible if its image in the total space is invertible. -/
private theorem isIso_homMk_of_map_fst [InnerFibration p] {T : O _⦋0⦌}
    {a b : (strictFiber p T) _⦋0⦌} (k : Edge a b)
    (hk : IsIso (homMk (k.map (pullback.fst p (SSet.const T))))) : IsIso (homMk k) := by
  have := quasicategory_strictFiber (p := p) T
  have : InnerFibration (pullback.snd p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ O)) := inferInstance
  refine (isIso_homMk_iff_nonempty_invStruct _).2 (nonempty_invStruct_of_isCocartesianEdge
    (p := pullback.snd p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ O)) k
    (isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback p _) _ ?_)
    ((isIso_homMk_iff_nonempty_invStruct _).1 ?_))
  · rw [SSet.yonedaEquiv_symm_comp]
    exact isCocartesianEdge_of_isIso_homMk p (k.map (pullback.fst p (SSet.const T)))
  · refine isIso_homMk_of_edge_eq _ _ ?_ (UniversalToposSheafMorphisms.isEquivalenceEdge_const
      (stdSimplex.obj₀Equiv.symm 0))
    exact SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

variable {T : O _⦋0⦌} {L : strictFiber p T ⟶ strictFiber p T}

/-- Suppose that the localization morphisms for a localization functor `L` of a fiber are
localization morphisms for `P` in the total space. Then an object of the fiber has the property `P`
if and only if it lies in the essential image of `L`. -/
theorem prop_iff_essentialImageProperty [InnerFibration p] (hL : IsLocalizationEndofunctor L)
    (h : ∀ k : Δ[1] ⟶ strictFiber p T, IsLocalizationMorphism (essentialImageProperty L) k →
      IsLocalizationMorphism P (k ≫ pullback.fst p (SSet.const T))) (c : (strictFiber p T) _⦋0⦌) :
    P (HomotopyCategory.mk ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) c)) ↔
      essentialImageProperty L (HomotopyCategory.mk c) := by
  have := quasicategory_strictFiber (p := p) T
  obtain ⟨α, hα⟩ := exists_unit_of_isLocalizationEndofunctor hL
  have h₁ := h _ (hα c)
  rw [SSet.yonedaEquiv_symm_comp] at h₁
  constructor
  · intro hc
    have := isIso_homMk_of_map_fst (homEdge α c) (h₁.isIso_homMk_of_mem hc)
    exact ⟨HomotopyCategory.mk c, ⟨(asIso (homMk (homEdge α c))).symm⟩⟩
  · intro hc
    have := (hα c).isIso_homMk_of_mem hc
    have h₂ := ((isLocalizationMorphism_iff_mem_arrowsInvertedBy P _).1 h₁).1
    have h₃ : IsIso (homMk ((homEdge α c).map (pullback.fst p (SSet.const T)))) :=
      (mapHomotopyCategory (pullback.fst p (SSet.const T))).map_isIso (homMk (homEdge α c))
    exact (P.prop_iff_of_isIso (homMk ((homEdge α c).map (pullback.fst p (SSet.const T))))).2
      (edgeTarget_yonedaEquiv_symm ((homEdge α c).map (pullback.fst p (SSet.const T))) ▸ h₂)

/-- Suppose that the localization morphisms for a localization functor `L` of a fiber are
localization morphisms for `P` in the total space. Then the converse holds for the edges of the
fiber. -/
theorem isLocalizationMorphism_essentialImageProperty [InnerFibration p]
    (hL : IsLocalizationEndofunctor L)
    (h : ∀ k : Δ[1] ⟶ strictFiber p T, IsLocalizationMorphism (essentialImageProperty L) k →
      IsLocalizationMorphism P (k ≫ pullback.fst p (SSet.const T)))
    {a b : (strictFiber p T) _⦋0⦌} (k : Edge a b)
    (hk : IsLocalizationMorphism P
      (SSet.yonedaEquiv.symm (k.map (pullback.fst p (SSet.const T))).edge)) :
    IsLocalizationMorphism (essentialImageProperty L) (SSet.yonedaEquiv.symm k.edge) := by
  have := quasicategory_strictFiber (p := p) T
  obtain ⟨α, hα⟩ := exists_unit_of_isLocalizationEndofunctor hL
  have h₁ : IsLocalizationMorphism P (SSet.yonedaEquiv.symm
      ((homEdge α a).map (pullback.fst p (SSet.const T))).edge) := by
    have := h _ (hα a)
    rwa [SSet.yonedaEquiv_symm_comp] at this
  have hb := ((isLocalizationMorphism_iff_mem_arrowsInvertedBy P _).1 hk).1
  rw [edgeTarget_yonedaEquiv_symm] at hb
  have hP := hb
  rw [prop_iff_essentialImageProperty hL h] at hb
  obtain ⟨g, hg⟩ := ((hα a).bijective_homMk_comp hb).2 (homMk k)
  obtain ⟨d, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
  refine (hα a).of_comp_isIso (hm := isIso_homMk_of_map_fst d ?_) inferInstance d hg
  obtain ⟨g', hg', hg''⟩ := h₁.exists_isIso_comp hk
  have hd : homMk (d.map (pullback.fst p (SSet.const T))) = homMk g' :=
    (h₁.bijective_homMk_comp hP).1 (Eq.trans ?_ hg''.symm)
  · rwa [hd]
  · exact (((mapHomotopyCategory (pullback.fst p (SSet.const T))).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory (pullback.fst p (SSet.const T))).map hg))

/-- Let `α` be a transformation from the identity of `X` to a functor `F` over `O` that lies over
the identity of `p` and whose components are localization morphisms for `P`. Let `L` be a
localization functor of a fiber whose localization morphisms are localization morphisms for `P` in
`X`. Then the restriction of `F` to the fiber is homotopic to `L`. -/
theorem areHomotopic_restriction [InnerFibration p] {F : X ⟶ X} (α : SSet.Homotopy (𝟙 X) F)
    (hαp : α.h ≫ p = fst _ _ ≫ p)
    (hα : ∀ x, IsLocalizationMorphism P (SSet.yonedaEquiv.symm (homEdge α x).edge))
    (hL : IsLocalizationEndofunctor L)
    (h : ∀ k : Δ[1] ⟶ strictFiber p T, IsLocalizationMorphism (essentialImageProperty L) k →
      IsLocalizationMorphism P (k ≫ pullback.fst p (SSet.const T)))
    {G : strictFiber p T ⟶ strictFiber p T}
    (hG : G ≫ pullback.fst p (SSet.const T) = pullback.fst p (SSet.const T) ≫ F) :
    AreHomotopic G L := by
  have := quasicategory_strictFiber (p := p) T
  obtain ⟨β, hβ⟩ := exists_unit_of_isLocalizationEndofunctor hL
  let H : strictFiber p T ⊗ (Δ[1] : SSet.{u}) ⟶ strictFiber p T :=
    pullback.lift (pullback.fst p (SSet.const T) ▷ (Δ[1] : SSet.{u}) ≫ α.h)
      (fst _ _ ≫ pullback.snd p (SSet.const T)) (by
        rw [Category.assoc, hαp, CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc,
          pullback.condition])
  let γ : SSet.Homotopy (𝟙 _) G := simplicialHomotopyOfCylinder H
    (pullback.hom_ext (by
      rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, α.h₀, Category.comp_id,
        Category.id_comp]) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (pullback.hom_ext (by
      rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, α.h₁, hG])
      (stdSimplex.isTerminalObj₀.hom_ext _ _))
  refine areHomotopic_of_forall_isLocalizationMorphism γ β (fun c ↦ ?_) hβ
  refine isLocalizationMorphism_essentialImageProperty hL h _ ?_
  have hc : lift (SSet.const c) (𝟙 _) ≫ H ≫ pullback.fst p (SSet.const T) =
      lift (SSet.const ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) c)) (𝟙 _) ≫ α.h := by
    rw [pullback.lift_fst, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
      SSet.const_comp]
  change IsLocalizationMorphism P (SSet.yonedaEquiv.symm
    ((pullback.fst p (SSet.const T)).app (op ⦋1⦌) (homEdge γ c).edge))
  rw [← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, Category.assoc]
  refine hc ▸ ?_
  rw [← homEdge_yoneda]
  exact hα _

end

end HigherAlgebra.Localization
