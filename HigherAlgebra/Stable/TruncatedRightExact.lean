module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherAlgebra.Stable.TruncationPair
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Stable.FullSubcategory
import HigherAlgebra.Stable.ConnectiveColimits
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.RightTExactRestriction
import HigherAlgebra.Stable.TruncatedConnectiveObjects
import HigherAlgebra.Stable.TruncationExchange
import HigherAlgebra.Stable.TruncationFunctors
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter5.ReflectorUnitEdges
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.HypercompleteModelPresentation
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.StronglySaturatedReflections

/-!
# Right exact functors followed by a truncation

Let `C` and `D` be stable quasicategories with t-structures, and let `F` be a right exact functor
from `C≥0` to `D≥0`. Then the composite of `F` with the truncation `D ⟶ D≤k` preserves geometric
realizations.

The functor `F` sends `C≥n` to `D≥n` for `n ≥ 0`. So the composite inverts the truncation maps
`x ⟶ τ≤k x`, and it is determined by its restriction to the objects of `C≥0` that lie in `C≤k`. This
restriction is a functor between quasicategories with truncated mapping spaces.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero)
open SSet (Edge Subcomplex)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  {P Q : ObjectProperty C.HomotopyCategory} {P' Q' : ObjectProperty D.HomotopyCategory}

omit [C.Quasicategory] in
private theorem range_le_of_corners {R : ObjectProperty C.HomotopyCategory}
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (h₀₀ : R (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))))
    (h₁₀ : R (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))))
    (h₀₁ : R (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))))
    (h₁₁ : R (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))) :
    Subcomplex.range σ ≤ fullSubcategory C R := by
  refine range_le_fullSubcategory_of_vertices _ _ ?_
  rintro ⟨a, b⟩
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective a
  obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective b
  change R (mk (σ.app _ (squareShapeVertex i j)))
  fin_cases i <;> fin_cases j
  exacts [h₀₀, h₀₁, h₁₀, h₁₁]

private theorem IsTruncationPair.left_of_isZero (hC : IsStable C)
    {A B : ObjectProperty C.HomotopyCategory} (h : IsTruncationPair A B) {z : C _⦋0⦌}
    (hz : IsZero C z) : A (mk z) := by
  obtain ⟨t⟩ := ((SimplicialMap.isHInitial_iff_isInitial z).2 hz.1).isInitial_homotopyCategory
  exact (h.left_iff hC).2 fun _ _ ↦ ⟨fun _ _ ↦ t.hom_ext _ _⟩

/-- A right exact functor from `C≥0` to `D≥0` sends `C≥n` to `D≥n` for each natural number `n`. -/
theorem IsTStructure.shift_app_of_isRightExact (hC : IsStable C) (hD : IsStable D)
    (h : IsTStructure P Q) (h' : IsTStructure P' Q')
    {F : (fullSubcategory C P : SSet.{u}) ⟶ (fullSubcategory D P' : SSet.{u})}
    (hF : IsRightExact F) (n : ℕ) (x : (fullSubcategory C P : SSet.{u}) _⦋0⦌)
    (hx : shift P n (mk x.1)) : shift P' n (mk (F.app (op ⦋0⦌) x).1) := by
  have hF' := (h.isTruncationPair_left hC).preservesSuspensions hC hD
    (((h.isTruncationPair_left hC).isRightExact_iff_preservesFiniteColimits_comp_ι hC hD
      (h'.isTruncationPair_left hD) F).1 hF)
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero, shift_zero hD h'.1]
    exact (mem_fullSubcategory_obj_zero _ _).1 (F.app (op ⦋0⦌) x).2
  | succ n ih =>
    obtain ⟨s, hs, hsx⟩ := hC.exists_isSuspensionFamily x.1 (0 + 1)
    have hs₀ : shift P n (mk (s 0)) := by
      rw [Nat.cast_succ, ← shift_shift hC h.1, ← hsx] at hx
      exact ((hs 0).shift_one_iff hC (isClosedUnderIsomorphisms_shift hC h.1 n)).1 hx
    have hP : P (mk (s 0)) := by
      have := h.shift_left_antitone hC (Int.natCast_nonneg n) _ hs₀
      rwa [shift_zero hC h.1] at this
    obtain ⟨σ, hσ, h₁₀, h₀₀, h₁₁⟩ := hs 0
    have hr : Subcomplex.range σ ≤ fullSubcategory C P :=
      range_le_of_corners (h₀₀ ▸ hP) ((h.isTruncationPair_left hC).left_of_isZero hC h₁₀)
        ((h.isTruncationPair_left hC).left_of_isZero hC hσ.1)
        ((h₁₁.trans hsx) ▸ (mem_fullSubcategory_obj_zero _ _).1 x.2)
    have e : Subcomplex.lift σ hr ≫ (fullSubcategory C P).ι = σ := Subcomplex.lift_ι σ hr
    obtain ⟨hτ, hτ'⟩ := hF' (Subcomplex.lift σ hr) (by rwa [e]) (by rwa [e])
    have hsus : IsSuspension (F.app (op ⦋0⦌) ⟨s 0, (mem_fullSubcategory_obj_zero _ _).2 hP⟩).1
        (F.app (op ⦋0⦌) x).1 :=
      ⟨_, hτ, hτ', congrArg (fun z ↦ (F.app (op ⦋0⦌) z).1) (Subtype.ext h₀₀),
        congrArg (fun z ↦ (F.app (op ⦋0⦌) z).1) (Subtype.ext (h₁₁.trans hsx))⟩
    rw [Nat.cast_succ, ← shift_shift hD h'.1]
    exact (hsus.shift_one_iff hD (isClosedUnderIsomorphisms_shift hD h'.1 n)).2 (ih _ hs₀)

/-- Let `G` be a functor on `C≥0` that preserves finite colimits and sends the objects of `C≥k+1` to
zero objects. If `a ⟶ x ⟶ t` is a fiber sequence in `C≥0` with `a` in `C≥k+1`, then `G` inverts the
map `x ⟶ t`. -/
private theorem exists_isIso_map_of_isFiberSequence (hC : IsStable C) (h : IsTStructure P Q)
    {k : ℤ} {E : SSet.{u}} [E.Quasicategory] {G : (fullSubcategory C P : SSet.{u}) ⟶ E}
    (hG : PreservesFiniteColimits G)
    (hz : ∀ x : (fullSubcategory C P : SSet.{u}) _⦋0⦌, shift P (k + 1) (mk x.1) →
      IsZero E (G.app (op ⦋0⦌) x))
    {τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (fullSubcategory C P : SSet.{u})}
    (hτ : IsFiberSequence (τ ≫ (fullSubcategory C P).ι))
    (h₀ : shift P (k + 1) (mk (τ.app (op ⦋0⦌) (squareShapeVertex 0 0)).1))
    (h₁ : shift Q k (mk (τ.app (op ⦋0⦌) (squareShapeVertex 1 1)).1)) :
    ∃ g : Edge (τ.app (op ⦋0⦌) (squareShapeVertex 1 0)) (τ.app (op ⦋0⦌) (squareShapeVertex 1 1)),
      IsLocalizationMorphism (shift Q k)
        (SSet.yonedaEquiv.symm (g.map (fullSubcategory C P).ι).edge) ∧ IsIso (homMk (g.map G)) := by
  have : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hp := h.isTruncationPair_left hC
  have hp' := h.isTruncationPair_add_one hC k
  obtain ⟨i, p, g, q, hs⟩ := exists_isSquareWithSides τ
  have hz₁ : IsZero E (G.app (op ⦋0⦌) (τ.app (op ⦋0⦌) (squareShapeVertex 0 1))) :=
    hz _ (hp'.left_of_isZero hC hτ.1)
  refine ⟨g, hp'.isLocalizationMorphism hC ⟨_, _, _, _, hτ, hs.comp _⟩ h₀ h₁, ?_⟩
  -- the image of the square is a pushout, and its left edge is a map of zero objects
  have hpo : IsPushoutSquare (τ ≫ G) := by
    have h₁ : IsColimitDiagram (horn20RightConeIsoSquare.hom ≫ τ) := by
      rw [← hp.isColimitDiagram_comp_ι_iff hC, Category.assoc]
      exact ((hC.isFiberSequence_iff_isCofiberSequence _).1 hτ).2
    have h₂ := hG (Λ[2, 0] : SSet.{u}) _ h₁
    rwa [Category.assoc] at h₂
  have hs' := hs.comp G
  refine (EdgeClass.isEquivalenceEdge_edge_iff _).1 ?_
  rw [hs'.bottom]
  refine (isPushoutSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_one _ ?_).1 hpo
  have h₂ := (EdgeClass.isEquivalenceEdge_edge_iff (p.map G)).2
    ((isZero_homotopyCategory (hz _ h₀)).isIso (isZero_homotopyCategory hz₁) _)
  rw [hs'.top] at h₂
  exact h₂

/-- A functor on `C≥0` that preserves finite colimits and sends the objects of `C≥k+1` to zero
objects inverts the truncation maps `x ⟶ τ≤k x`. -/
private theorem isIso_map_of_isLocalizationMorphism (hC : IsStable C) (h : IsTStructure P Q)
    {k : ℤ} {E : SSet.{u}} [E.Quasicategory] {G : (fullSubcategory C P : SSet.{u}) ⟶ E}
    (hG : PreservesFiniteColimits G)
    (hz : ∀ x : (fullSubcategory C P : SSet.{u}) _⦋0⦌, shift P (k + 1) (mk x.1) →
      IsZero E (G.app (op ⦋0⦌) x))
    {x y : (fullSubcategory C P : SSet.{u}) _⦋0⦌} (f : Edge x y)
    (hf : IsLocalizationMorphism (shift Q k)
      (SSet.yonedaEquiv.symm (f.map (fullSubcategory C P).ι).edge)) :
    IsIso (homMk (f.map G)) := by
  have hX (x : (fullSubcategory C P : SSet.{u}) _⦋0⦌) : P (mk x.1) :=
    (mem_fullSubcategory_obj_zero _ _).1 x.2
  rcases lt_or_ge k (-1) with hk | hk
  · have hz' (x) : IsZero E (G.app (op ⦋0⦌) x) := hz x (h.shift_left_antitone hC
      (show k + 1 ≤ 0 by lia) _ (by rw [shift_zero hC h.1]; exact hX x))
    exact (isZero_homotopyCategory (hz' x)).isIso (isZero_homotopyCategory (hz' y)) _
  have : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hp := h.isTruncationPair_left hC
  have hp' := h.isTruncationPair_add_one hC k
  have hy : shift Q k (mk y.1) :=
    ((isLocalizationMorphism_iff_isIso_precompose_edge _ (f.map (fullSubcategory C P).ι)).1 hf).1
  obtain ⟨a, t, i, g, hfg, ha, ht⟩ := hp'.exists_hasFiberSequence x.1
  obtain ⟨m, hmi, -⟩ := (hp'.isLocalizationMorphism hC hfg ha ht).exists_isIso_comp hf
  have htP : P (mk t) := hp.isClosedUnderIsomorphisms_left.of_iso (asIso (homMk m)).symm (hX y)
  have haP : P (mk a) := by
    have := h.shift_left_antitone hC (show 0 ≤ k + 1 by lia) _ ha
    rwa [shift_zero hC h.1] at this
  obtain ⟨σ, z, p, q, hσ, hs⟩ := hfg
  obtain ⟨h₀₀, h₁₀, h₀₁, h₁₁⟩ := hs.corners
  have hr : Subcomplex.range σ ≤ fullSubcategory C P :=
    range_le_of_corners (h₀₀ ▸ haP) (h₁₀ ▸ hX x) (hp.left_of_isZero hC hσ.1) (h₁₁ ▸ htP)
  have e : Subcomplex.lift σ hr ≫ (fullSubcategory C P).ι = σ := Subcomplex.lift_ι σ hr
  have ht' : shift Q k (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) := h₁₁ ▸ ht
  obtain ⟨g', hg', hG'⟩ := exists_isIso_map_of_isFiberSequence hC h hG hz
    (τ := Subcomplex.lift σ hr) (by rwa [e]) (by
      change shift P (k + 1) (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)))
      rwa [h₀₀]) ht'
  obtain rfl : x = (Subcomplex.lift σ hr).app (op ⦋0⦌) (squareShapeVertex 1 0) :=
    Subtype.ext h₁₀.symm
  obtain ⟨n, hn, hn'⟩ := hg'.exists_isIso_comp hf
  obtain ⟨φ⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  let n' : mk ((Subcomplex.lift σ hr).app (op ⦋0⦌) (squareShapeVertex 1 1)) ⟶ mk y :=
    φ.preimage (homMk n)
  have hn₁ : (SSet.mapHomotopyCategory (fullSubcategory C P).ι).map n' = homMk n :=
    φ.map_preimage _
  have : IsIso ((SSet.mapHomotopyCategory (fullSubcategory C P).ι).map n') := by
    rw [hn₁]
    exact hn
  have := φ.isIso_of_isIso_map n'
  have hf' : homMk f = homMk g' ≫ n' := φ.map_injective (by
    rw [Functor.map_comp, hn₁]
    exact hn'.symm)
  have h₂ : IsIso ((SSet.mapHomotopyCategory G).map (homMk g')) := hG'
  change IsIso ((SSet.mapHomotopyCategory G).map (homMk f))
  rw [hf', Functor.map_comp]
  infer_instance

/-- Let `t` have a section `j` up to homotopy, and let `H` be homotopic to `t ≫ j ≫ H`. If `t` and
`H` preserve colimits of shape `K`, then so does `j ≫ H`. -/
private theorem preservesColimitsOfShape_of_areHomotopic {A B E K : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] [E.Quasicategory] {t : A ⟶ B} {j : B ⟶ A} {H : A ⟶ E}
    (h₁ : AreHomotopic (j ≫ t) (𝟙 B)) (h₂ : AreHomotopic (t ≫ j ≫ H) H)
    (hA : HasColimitsOfShape K A) (ht : PreservesColimitsOfShape K t)
    (hH : PreservesColimitsOfShape K H) : PreservesColimitsOfShape K (j ≫ H) := by
  intro c hc
  obtain ⟨c₀, e, hc₀⟩ := hA (simplicialJoinInl K Δ[0] ≫ c ≫ j)
  have a : AreHomotopic (c₀ ≫ t) c := by
    refine areHomotopic_of_isColimitDiagram_of_areHomotopic_base (ht c₀ hc₀) hc ?_
    change AreHomotopic (simplicialJoinInl K Δ[0] ≫ c₀ ≫ t) (simplicialJoinInl K Δ[0] ≫ c)
    rw [← Category.assoc, e]
    have := h₁.comp_left (simplicialJoinInl K Δ[0] ≫ c)
    rw [Category.comp_id] at this
    simpa only [Category.assoc] using this
  have b := (isColimitDiagram_comp_iff_of_areHomotopic h₂.symm c₀).1 (hH c₀ hc₀)
  have d := a.comp_right (j ≫ H)
  rw [Category.assoc] at d
  exact (isColimitDiagram_iff_of_areHomotopic d).1 b

/-- The inclusion of the intersection of two classes in the first class. -/
private abbrev infLeft (A B : ObjectProperty C.HomotopyCategory) :
    (fullSubcategory C (A ⊓ B) : SSet.{u}) ⟶ (fullSubcategory C A : SSet.{u}) :=
  Subcomplex.homOfLE fun _ _ hs v ↦ (hs v).1

/-- The inclusion of the intersection of two classes in the second class. -/
private abbrev infRight (A B : ObjectProperty C.HomotopyCategory) :
    (fullSubcategory C (A ⊓ B) : SSet.{u}) ⟶ (fullSubcategory C B : SSet.{u}) :=
  Subcomplex.homOfLE fun _ _ hs v ↦ (hs v).2

/-- A reflection to a class restricts to a reflection of the first class of a truncation pair. -/
private theorem IsTruncationPair.exists_isQuasicategoryLeftAdjoint_infLeft (hC : IsStable C)
    {A A' B : ObjectProperty C.HomotopyCategory} (h : IsTruncationPair A A')
    (hB : A' ≤ B ∨ B ≤ A') {L : C ⟶ (fullSubcategory C B : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B).ι) :
    ∃ T : (fullSubcategory C A : SSet.{u}) ⟶ (fullSubcategory C (A ⊓ B) : SSet.{u}),
      T ≫ infRight A B = (fullSubcategory C A).ι ≫ L ∧
      IsQuasicategoryLeftAdjoint T (infLeft A B) ∧ AreHomotopic (infLeft A B ≫ T) (𝟙 _) := by
  have : (fullSubcategory C A : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory C B : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory C (A ⊓ B) : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hi : infRight A B ≫ (fullSubcategory C B).ι = (fullSubcategory C (A ⊓ B)).ι :=
    Subcomplex.homOfLE_ι _
  have hj : infLeft A B ≫ (fullSubcategory C A).ι = (fullSubcategory C (A ⊓ B)).ι :=
    Subcomplex.homOfLE_ι _
  obtain ⟨T, hT, -⟩ := h.existsUnique_restrict_leftAdjoint hC hB hL hi
  have hff : SimplicialMap.IsFullyFaithful (infRight A B) :=
    HigherToposTheory.HypercompletePresentation.isFullyFaithful_of_comp
      (isFullyFaithful_fullSubcategory_ι B)
      (hi ▸ isFullyFaithful_fullSubcategory_ι (A ⊓ B))
  refine ⟨T, hT, isQuasicategoryLeftAdjoint_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι A)
    hff hL ?_ ?_, ?_⟩
  · rw [hT]
    exact .refl _
  · rw [hi, hj]
    exact .refl _
  · apply PresheafToposCotensors.areHomotopic_of_comp_fullSubcategory_ι
    rw [← hi, Category.assoc, ← Category.assoc T, hT, Category.assoc, ← Category.assoc, hj, ← hi,
      Category.assoc, Category.id_comp]
    exact ((areHomotopic_ι_comp_reflector hL).comp_right (fullSubcategory C B).ι).comp_left
      (infRight A B)

/-- The truncation to `C≤n` of a simplicial object of `C≥0` has a geometric realization in `C≤n`. -/
theorem IsTStructure.exists_isColimitDiagram_simplicialObjectShape_comp_leftAdjoint
    (hC : IsStable C) (h : IsTStructure P Q) {k : ℤ}
    {L : C ⟶ (fullSubcategory C (shift Q k) : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C (shift Q k)).ι)
    (p : simplicialObjectShape.{u} ⟶ (fullSubcategory C P : SSet.{u})) :
    ∃ c : simplicialJoin simplicialObjectShape (Δ[0] : SSet.{u}) ⟶
        (fullSubcategory C (shift Q k) : SSet.{u}),
      simplicialJoinInl _ Δ[0] ≫ c = (p ≫ (fullSubcategory C P).ι) ≫ L ∧ IsColimitDiagram c := by
  have hp := h.isTruncationPair_left hC
  have hB : shift Q (-1) ≤ shift Q k ∨ shift Q k ≤ shift Q (-1) :=
    (le_total (-1) k).imp (fun a ↦ h.shift_right_mono hC a) fun a ↦ h.shift_right_mono hC a
  obtain ⟨T, hT, -⟩ := hp.exists_isQuasicategoryLeftAdjoint_infLeft hC hB hL
  obtain ⟨R, hR⟩ := hp.exists_isQuasicategoryLeftAdjoint_ι hC
  obtain ⟨R', -, hR'⟩ := hp.exists_restrict_rightAdjoint hC (h.isTruncationPair_add_one hC k) hB hR
    (i := infRight P (shift Q k)) (Subcomplex.homOfLE_ι _)
    (j := infLeft P (shift Q k)) (Subcomplex.homOfLE_ι _)
  obtain ⟨c, hc, hc'⟩ := h.hasColimitsOfShape_simplicialObjectShape_inf_shift hC k (p ≫ T)
  refine ⟨c ≫ infRight P (shift Q k), ?_, hR'.isColimitDiagram_comp c hc'⟩
  rw [← Category.assoc, hc, Category.assoc, hT, Category.assoc]

/-- Let `F` be a right exact functor from `C≥0` to `D≥0`, where `C` and `D` are stable
quasicategories with t-structures. Then the composite of `F` with the truncation `D ⟶ D≤k`
preserves geometric realizations. -/
theorem IsTStructure.preservesColimitsOfShape_simplicialObjectShape_comp_leftAdjoint
    (hC : IsStable C) (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q')
    {F : (fullSubcategory C P : SSet.{u}) ⟶ (fullSubcategory D P' : SSet.{u})}
    (hF : IsRightExact F) {k : ℤ} {L : D ⟶ (fullSubcategory D (shift Q' k) : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory D (shift Q' k)).ι) :
    PreservesColimitsOfShape simplicialObjectShape (F ≫ (fullSubcategory D P').ι ≫ L) := by
  have hp := h.isTruncationPair_left hC
  have hp' := h'.isTruncationPair_left hD
  have hk' := h'.isTruncationPair_add_one hD k
  have hB : shift Q (-1) ≤ shift Q k ∨ shift Q k ≤ shift Q (-1) :=
    (le_total (-1) k).imp (fun a ↦ h.shift_right_mono hC a) fun a ↦ h.shift_right_mono hC a
  have hB' : shift Q' (-1) ≤ shift Q' k ∨ shift Q' k ≤ shift Q' (-1) :=
    (le_total (-1) k).imp (fun a ↦ h'.shift_right_mono hD a) fun a ↦ h'.shift_right_mono hD a
  have : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory D P' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory C (shift Q k) : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory D (shift Q' k) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  have : (fullSubcategory C (P ⊓ shift Q k) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  have : (fullSubcategory D (P' ⊓ shift Q' k) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨M, hM⟩ := (h.isTruncationPair_add_one hC k).isReflectiveSubcategory hC
  obtain ⟨T, hT, adj, h₁⟩ := hp.exists_isQuasicategoryLeftAdjoint_infLeft hC hB hM
  obtain ⟨T', hT', adj', -⟩ := hp'.exists_isQuasicategoryLeftAdjoint_infLeft hD hB' hL
  have hG : PreservesFiniteColimits (F ≫ T') := fun K _ c hc ↦ by
    rw [← Category.assoc]
    exact adj'.isColimitDiagram_comp _
      ((hp.isRightExact_iff_preservesFiniteColimits hC F).1 hF K c hc)
  have hz (x : (fullSubcategory C P : SSet.{u}) _⦋0⦌) (hx : shift P (k + 1) (mk x.1)) :
      IsZero _ ((F ≫ T').app (op ⦋0⦌) x) := by
    have hFx : shift P' (k + 1) (mk (F.app (op ⦋0⦌) x).1) := by
      rcases le_or_gt 0 (k + 1) with hk | hk
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk
        rw [hn] at hx ⊢
        exact h.shift_app_of_isRightExact hC hD h' hF n x hx
      · refine h'.shift_left_antitone hD hk.le _ ?_
        rw [shift_zero hD h'.1]
        exact (mem_fullSubcategory_obj_zero _ _).1 (F.app (op ⦋0⦌) x).2
    have e : ((F ≫ T').app (op ⦋0⦌) x).1 = (L.app (op ⦋0⦌) (F.app (op ⦋0⦌) x).1).1 := by
      have := ConcreteCategory.congr_hom (congr_app hT' (op ⦋0⦌)) (F.app (op ⦋0⦌) x)
      exact congrArg Subtype.val this
    refine isZero_of_isZero_fullSubcategory_ι ?_
    rw [e]
    exact hk'.isZero_of_mem hD (hk'.left_app_leftAdjoint hD (.inl le_rfl) hL hFx)
      ((mem_fullSubcategory_obj_zero _ _).1 (L.app _ _).2)
  have h₂ : AreHomotopic (T ≫ infLeft P (shift Q k) ≫ F ≫ T') (F ≫ T') := by
    -- the unit of the reflection `M`, restricted to `C≥0`
    obtain ⟨V, hV₀, hV₁, hV⟩ := hM.exists_unitCylinder
    have hTM : (T ≫ infLeft P (shift Q k)) ≫ (fullSubcategory C P).ι =
        (fullSubcategory C P).ι ≫ M ≫ (fullSubcategory C (shift Q k)).ι := by
      rw [← Category.assoc _ M, ← hT]
      rfl
    obtain ⟨U, hU, hU₀, hU₁⟩ := SliceClassification.exists_cylinder_lift ⟨P, rfl⟩
      ((fullSubcategory C P).ι ▷ Δ[1] ≫ V)
      (𝟙 _) (T ≫ infLeft P (shift Q k))
      ((SSet.ι₀_comp_assoc _ _).trans (by rw [hV₀, Category.id_comp, Category.comp_id]))
      ((SSet.ι₁_comp_assoc _ _).trans (by rw [hV₁, hTM]))
    have key := areHomotopic_of_pointwise_isIso (U ≫ F ≫ T') rfl rfl fun x ↦ by
      let f := lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ U
      obtain ⟨e, he⟩ := exists_edge_yonedaEquiv_symm f rfl rfl
      have ht : f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
          (T ≫ infLeft P (shift Q k)).app (op ⦋0⦌) x := by
        rw [← hU₁]
        exact congrArg (U.app _) (Prod.ext
          (show (SSet.const x : (Δ[1] : SSet.{u}) ⟶ _).app _ _ = x by simp) (by simp; rfl))
      have hloc : IsLocalizationMorphism (shift Q k)
          (SSet.yonedaEquiv.symm (e.map (fullSubcategory C P).ι).edge) := by
        refine .of_mem_arrowsInvertedBy ?_ ?_
        · refine (congrArg (fun z ↦ shift Q k (mk z.1)) ht).mpr ?_
          exact ((mem_fullSubcategory_obj_zero _ _).1 (T.app (op ⦋0⦌) x).2).2
        · rw [yonedaEquiv_symm_edge_map, he, Category.assoc, hU,
            ← Category.assoc, lift_whiskerRight, SSet.const_comp]
          exact (hV _).1
      have hiso := isIso_map_of_isLocalizationMorphism hC h hG hz e hloc
      rw [← EdgeClass.isEquivalenceEdge_edge_iff, yonedaEquiv_symm_edge_map,
        he, Category.assoc] at hiso
      exact hiso
    rw [← Category.assoc, hU₀, Category.id_comp, ← Category.assoc, hU₁, Category.assoc] at key
    exact key.symm
  have hfin : PreservesFiniteColimits (infLeft P (shift Q k) ≫ F ≫ T') := fun K _ ↦
    preservesColimitsOfShape_of_areHomotopic h₁ h₂
      (hp.hasColimitsOfShape_fullSubcategory_left hC (hC.admitsFiniteColimits K))
      (fun c hc ↦ adj.isColimitDiagram_comp c hc) (hG K)
  have hreal := h.preservesColimitsOfShape_simplicialObjectShape_inf_shift hC hD h' hfin
  obtain ⟨R, hR⟩ := hp'.exists_isQuasicategoryLeftAdjoint_ι hD
  obtain ⟨R', -, hR'⟩ := hp'.exists_restrict_rightAdjoint hD hk' hB' hR
    (i := infRight P' (shift Q' k)) (Subcomplex.homOfLE_ι _)
    (j := infLeft P' (shift Q' k)) (Subcomplex.homOfLE_ι _)
  intro c hc
  have h₃ := hreal _ (adj.isColimitDiagram_comp c hc)
  rw [Category.assoc] at h₃
  have h₄ := hR'.isColimitDiagram_comp _ ((isColimitDiagram_comp_iff_of_areHomotopic h₂ c).1 h₃)
  have e : (F ≫ T') ≫ infRight P' (shift Q' k) = F ≫ (fullSubcategory D P').ι ≫ L := by
    rw [Category.assoc, hT']
  rw [← e]
  exact h₄

end HigherAlgebra.Stable
