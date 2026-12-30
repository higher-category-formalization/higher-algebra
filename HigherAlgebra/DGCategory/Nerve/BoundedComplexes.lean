module

public import HigherAlgebra.DGCategory.Nerve.FullChainComplexes
public import HigherAlgebra.Homology.BoundedChainComplex
public import HigherAlgebra.Homology.MappingCone
public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.DGCategory.Nerve.ChainComplexesStable
import HigherAlgebra.DGCategory.Nerve.ChainComplexesUnderlying
import HigherAlgebra.DGCategory.Nerve.MappingCones
import HigherAlgebra.DGCategory.Nerve.Quasicategory
import HigherAlgebra.Stable.LoopObjects

/-!
# Stable ∞-categories of bounded chain complexes

Let `A` be a preadditive category with finite biproducts, and let `Q` be a property of the chain
complexes in `A`. Suppose that `Q` holds for a zero complex, for the mapping cone of each map
between complexes with the property, and for the desuspension of each complex with the property. We
prove that the differential graded nerve of the complexes with the property `Q` is a stable
quasicategory. The complexes that are bounded below are an example.

This nerve is a full subcategory of the stable quasicategory of all chain complexes. A mapping cone
gives the cofiber of an edge. The desuspension of `K` is the complex `Z` with `K.X (n + 1)` in
degree `n` and the negative of the differential of `K`. Then `K` is a mapping cone of the map from
`Z` to a zero complex, so `Z` is a loop object of `K`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open HigherAlgebra.DGCategory HigherAlgebra.DGNerve HigherAlgebra.Pointed
open scoped Simplicial

universe v u

namespace HigherAlgebra

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- Every chain complex `K` is a mapping cone of a map from a complex to a zero complex. -/
theorem exists_isMappingCone_of_isZero (K : ChainComplex A ℤ) {O : ChainComplex A ℤ}
    (hO : Limits.IsZero O) :
    ∃ (Z : ChainComplex A ℤ) (j : ∀ n : ℤ, Z.X (n - 1) ⟶ K.X n),
      IsMappingCone (0 : Z ⟶ O) (0 : O ⟶ K) j := by
  let Z : ChainComplex A ℤ :=
    { X := fun n => K.X (n + 1)
      d := fun m n => -K.d (m + 1) (n + 1)
      shape := fun m n h => by
        rw [K.shape _ _ (by simp only [ComplexShape.down_Rel] at h ⊢; lia), neg_zero]
      d_comp_d' := fun m n p _ _ => by simp }
  refine ⟨Z, fun n => (K.XIsoOfEq (sub_add_cancel n 1)).hom, fun n => ⟨⟨?_⟩, ?_⟩⟩
  · exact BinaryCofan.IsColimit.mk _ (fun _ b => (K.XIsoOfEq (sub_add_cancel n 1)).inv ≫ b)
      (fun _ _ => (isZero_X_of_isZero hO n).eq_of_src _ _) (fun _ _ => by simp)
      fun _ _ m _ h => by simp [← h]
  · simp [Z]

/-- The inclusion of the source of `f` in the mapping cone has a retraction in each degree. -/
theorem IsMappingCone.exists_retraction_right {X Y K : ChainComplex A ℤ} {f : X ⟶ Y} {i : Y ⟶ K}
    {j : ∀ n : ℤ, X.X (n - 1) ⟶ K.X n} (h : IsMappingCone f i j) (n : ℤ) :
    ∃ r : K.X n ⟶ X.X (n - 1), j n ≫ r = 𝟙 _ :=
  ⟨(h n).1.some.desc (BinaryCofan.mk 0 (𝟙 _)), (h n).1.some.fac _ ⟨.right⟩⟩

variable [HasFiniteBiproducts A]

private theorem exists_isCofiberSequence (M : (chainComplexDGCategory A).NerveModel)
    {X Y K : ChainComplex A ℤ} {f : X ⟶ Y} {i : Y ⟶ K} {j : ∀ n : ℤ, X.X (n - 1) ⟶ K.X n}
    (h : IsMappingCone f i j) :
    ∃ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ M.toSSet, IsCofiberSequence σ ∧
      M.edge (SSet.yonedaEquiv (squareTopEdge σ)) = ⟨X, Y, (chainMapEquivZeroCycles f).1⟩ ∧
      M.vertex (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) = X ∧
      M.vertex (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) = Y ∧
      M.vertex (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) = K := by
  have := hasBinaryBiproducts_of_finite_biproducts A
  obtain ⟨E, i₀, j₀, h₀⟩ := exists_isMappingCone (𝟙 X)
  obtain ⟨g, -, -, H⟩ := h₀.exists_isPushoutSquare h
  obtain ⟨σ, h₁, -, h₂, h₃⟩ := H M
  let t : ((Δ[1] : SSet.{max u v}) ⊗ Δ[1]) _⦋2⦌ :=
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 1),
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0))
  have ht : (M.equiv 2 (σ.app (op ⦋2⦌) t)).1 =
    ofComposableArrows chainMapEquivZeroCycles (ComposableArrows.mk₂ f i) := h₁
  have hv (l : Fin 3) (a b : Fin 2)
      (e : ((Δ[1] : SSet.{max u v}) ⊗ Δ[1]).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ l).op t =
        squareShapeVertex a b) :
      M.vertex (σ.app (op ⦋0⦌) (squareShapeVertex a b)) =
        (ComposableArrows.mk₂ f i).obj l := by
    rw [← e, NatTrans.naturality_apply, M.vertex_map_const, ht]
    rfl
  refine ⟨σ, ⟨h₂, h₃⟩, ?_, hv 0 0 0 ?_, hv 1 1 0 ?_, hv 2 1 1 ?_⟩
  · have e : SSet.yonedaEquiv (squareTopEdge σ) = M.toSSet.δ 2 (σ.app (op ⦋2⦌) t) := by
      refine Eq.trans ?_ (NatTrans.naturality_apply σ (SimplexCategory.δ 2).op t)
      refine congrArg (σ.app (op ⦋1⦌)) (Prod.ext ?_ ?_) <;>
        exact SSet.stdSimplex.ext _ _ (by decide)
    rw [e]
    refine (M.edge_δ_of_triangle_eq _ _ _ _ _ _ _ _ rfl).1.trans ((congrArg
      (fun x : (chainComplexDGCategory A).Family 2 => (⟨x.1 0, x.1 1, x.2 {0, 1} hasEnds_zero_one⟩ :
        Σ X Y, ((chainComplexDGCategory A).Map X Y).X 0)) ht).trans ?_)
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (ofComposableArrows_pair
      chainMapEquivZeroCycles (ComposableArrows.mk₂ f i) hasEnds_zero_one))))
  all_goals
    refine Prod.ext ?_ ?_ <;> exact SSet.stdSimplex.ext _ _ (by decide)

/-- Let `Q` be a property of chain complexes that holds for a zero complex and is closed under
mapping cones and desuspensions. Then the differential graded nerve of the complexes with the
property `Q` is a stable quasicategory. -/
theorem quasicategory_and_isStable_of_isMappingCone (Q : ObjectProperty (ChainComplex A ℤ))
    (hz : ∃ Z, Limits.IsZero Z ∧ Q Z)
    (hc : ∀ {X Y K : ChainComplex A ℤ} {f : X ⟶ Y} {i : Y ⟶ K}
      {j : ∀ n : ℤ, X.X (n - 1) ⟶ K.X n}, IsMappingCone f i j → Q X → Q Y → Q K)
    (hl : ∀ {Z O K : ChainComplex A ℤ} {i : O ⟶ K} {j : ∀ n : ℤ, Z.X (n - 1) ⟶ K.X n},
      IsMappingCone (0 : Z ⟶ O) i j → Limits.IsZero O → Q K → Q Z)
    (N : (fullChainComplexDGCategory Q).NerveModel) :
    N.toSSet.Quasicategory ∧ Stable.IsStable N.toSSet := by
  let M := (chainComplexDGCategory A).nerveModel
  obtain ⟨_, hM⟩ := quasicategory_and_isStable_of_chainComplexes M
  have := N.quasicategory
  have := hasBinaryBiproducts_of_finite_biproducts A
  let P := M.inRange fun K : Q.FullSubcategory => K.obj
  have hP (x : M.toSSet _⦋0⦌) : P (SSet.HomotopyCategory.mk x) ↔ Q (M.vertex x) :=
    ⟨fun ⟨K, hK⟩ => (congrArg Q hK).mp K.property, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  have : (HigherToposTheory.fullSubcategory M.toSSet P : SSet.{max u v}).Quasicategory :=
    fullSubcategory_quasicategory P
  obtain ⟨Φ⟩ := M.nonempty_iso_fullSubcategory N (fullSubcategory_obj_injective Q)
  refine ⟨N.quasicategory, (Stable.isStable_iff_of_categoricalEquivalences
    (MorphismProperty.of_isIso SSet.categoricalEquivalences Φ.hom)).2 ?_⟩
  obtain ⟨O, hO, hQO⟩ := hz
  obtain ⟨o, ho⟩ := M.vertex_bijective.2 O
  refine hM.fullSubcategory_of_loops ⟨o, M.isZero_of_isZero_chainComplex hO ho,
    (hP o).2 (ho ▸ hQO)⟩ (fun f hf => ?_) fun c hc' => ?_
  · let s := SSet.yonedaEquiv f
    have hv (i : Fin 2) : Q (M.vertex (M.toSSet.δ i s)) := (hP _).1
      ((mem_fullSubcategory_obj_zero P _).1 (by
        rw [← Equiv.symm_apply_apply SSet.yonedaEquiv f] at hf
        exact hf _ ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i), rfl⟩))
    obtain ⟨φ, hφ⟩ := chainMapEquivZeroCycles.surjective
      ⟨_, (M.exists_edge_eq_iff _ _ _).1 ⟨s, rfl⟩⟩
    obtain ⟨h₀, h₁⟩ := M.vertex_δ_of_edge_eq s _ _ _ rfl
    obtain ⟨K, i, j, h⟩ := exists_isMappingCone φ
    obtain ⟨σ, hσ, e, -, -, h₂⟩ := exists_isCofiberSequence M h
    refine ⟨σ, hσ, SSet.yonedaEquiv.injective (M.edge_injective (e.trans ?_)),
      (hP _).2 (h₂ ▸ hc h (h₀ ▸ hv 1) (h₁ ▸ hv 0))⟩
    rw [hφ]
    rfl
  · obtain ⟨Z, j, h⟩ := exists_isMappingCone_of_isZero (M.vertex c) hO
    obtain ⟨σ, hσ, -, h₀, h₁, h₂⟩ := exists_isCofiberSequence M h
    exact ⟨σ, (hM.isFiberSequence_iff_isCofiberSequence σ).2 hσ,
      M.isZero_of_isZero_chainComplex hO h₁, M.vertex_bijective.1 h₂,
      (hP _).2 (h₀ ▸ hl h hO ((hP c).1 hc'))⟩

/-- The differential graded nerve of the bounded below chain complexes in a preadditive category
with finite biproducts is a stable quasicategory. -/
theorem quasicategory_and_isStable_of_boundedBelow
    (N : (fullChainComplexDGCategory (Homology.boundedBelow A)).NerveModel) :
    N.toSSet.Quasicategory ∧ Stable.IsStable N.toSSet := by
  have := hasZeroObject_of_hasFiniteBiproducts A
  refine quasicategory_and_isStable_of_isMappingCone _ ?_ (fun h hX hY => ?_)
    (fun h _ hK => ?_) N
  · obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := ChainComplex A ℤ)
    exact ⟨Z, hZ, .of_forall fun n => isZero_X_of_isZero hZ n⟩
  · rw [Homology.boundedBelow_iff] at hX hY ⊢
    obtain ⟨a, ha⟩ := hX
    obtain ⟨b, hb⟩ := hY
    exact ⟨min a b, fun n hn => (IsZero.iff_id_eq_zero _).2 (h.hom_ext_f
      ((hb n (by lia)).eq_of_src _ _) ((ha (n - 1) (by lia)).eq_of_src _ _))⟩
  · rw [Homology.boundedBelow_iff] at hK ⊢
    obtain ⟨a, ha⟩ := hK
    refine ⟨a - 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m - 1 := ⟨n + 1, by lia⟩
    obtain ⟨r, hr⟩ := h.exists_retraction_right n
    exact (IsZero.iff_id_eq_zero _).2
      (hr.symm.trans (by rw [(ha n (by lia)).eq_of_src r 0, comp_zero]))

end HigherAlgebra
