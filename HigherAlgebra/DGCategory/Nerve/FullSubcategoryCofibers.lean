module

public import HigherAlgebra.DGCategory.Nerve.ComplexHomotopyCategory
public import HigherAlgebra.DGCategory.Nerve.StrictSquares
public import HigherAlgebra.Homology.MappingCone
public import HigherAlgebra.Pointed.FiberSequences
import HigherAlgebra.DGCategory.Nerve.ChainComplexesUnderlying
import HigherAlgebra.DGCategory.Nerve.ZeroObjects
import HigherAlgebra.Homology.MappingComplexPushout
import HigherAlgebra.Pointed.FiberUniqueness

/-!
# Cofibers in the nerve of a category of chain complexes

Let `Q` be a property of the chain complexes in a preadditive category with finite biproducts.
Suppose that `Q` holds for a zero complex and for the mapping cone of each map between complexes
with the property. We prove that the cofiber of an edge in the differential graded nerve of the
complexes with the property `Q` is the mapping cone of the chain map of the edge.

The mapping cone is the pushout of the chain map along the inclusion in a contractible complex. This
square of chain complexes gives a cofiber sequence in the nerve. Two cofibers of the same edge are
isomorphic in the homotopy category.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open HigherAlgebra.DGCategory HigherAlgebra.MappingComplex HigherAlgebra.DGNerve
open HigherAlgebra.Pointed
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Preadditive A] {Q : ObjectProperty (ChainComplex A ℤ)}

/-- A pushout square of chain complexes is a mapping pushout. -/
theorem isMappingPushout [HasZeroObject A] {X Y Z T : Q.FullSubcategory}
    {f : X ⟶ Y} {g : X ⟶ Z} {f' : Y ⟶ T} {g' : Z ⟶ T} (sq : CommSq f g f' g')
    (h : IsPushout f.hom g.hom f'.hom g'.hom) :
    (fullChainComplexUnderlyingCategory Q).IsMappingPushout sq where
  ext {K p x y} h₁ h₂ := by
    refine moduleComplexPrecomp_ext h K.obj p x y (funext fun n => ?_) (funext fun n => ?_)
    · exact (comp_chainMapEquivZeroCycles_right g'.hom x n).symm.trans ((congrFun h₂ n).trans
        (comp_chainMapEquivZeroCycles_right g'.hom y n))
    · exact (comp_chainMapEquivZeroCycles_right f'.hom x n).symm.trans ((congrFun h₁ n).trans
        (comp_chainMapEquivZeroCycles_right f'.hom y n))
  exists_eq {K p} x y hxy := by
    obtain ⟨z, h₁, h₂⟩ := exists_moduleComplexPrecomp_eq h K.obj p y x (funext fun n =>
      (comp_chainMapEquivZeroCycles_right g.hom y n).symm.trans ((congrFun hxy n).symm.trans
        (comp_chainMapEquivZeroCycles_right f.hom x n)))
    exact ⟨z, funext fun n => (comp_chainMapEquivZeroCycles_right f'.hom z n).trans
      (congrFun h₂ n), funext fun n => (comp_chainMapEquivZeroCycles_right g'.hom z n).trans
        (congrFun h₁ n)⟩

variable (M : (fullChainComplexDGCategory Q).NerveModel)

/-- The vertex of a contractible complex is a zero object of the nerve. -/
theorem isZero_of_homotopy_id_zero_of_property (hz : ∃ Z, Limits.IsZero Z ∧ Q Z)
    {x : M.toSSet _⦋0⦌} (h : Nonempty (Homotopy (𝟙 (M.vertex x).obj) 0)) :
    LeanFormalizations.Quasicategories.IsZero M.toSSet x := by
  obtain ⟨Z, hZ, hQ⟩ := hz
  obtain ⟨H⟩ := h
  obtain ⟨z, hz⟩ := M.vertex_bijective.2 ⟨Z, hQ⟩
  refine M.isZero_of_isHomotopyInverse (U := fullChainComplexUnderlyingCategory Q) (X := ⟨Z, hQ⟩)
    (Y := M.vertex x) (f := ObjectProperty.homMk 0) (g := ObjectProperty.homMk 0) ?_ hz rfl
    (M.isZero_of_subsingleton (Z := ⟨Z, hQ⟩)
      (fun _ q => ⟨fun _ _ => funext fun n => (isZero_X_of_isZero hZ (n + q)).eq_of_tgt _ _⟩)
      (fun _ _ => ⟨fun _ _ => funext fun n => (isZero_X_of_isZero hZ n).eq_of_src _ _⟩) hz)
  exact isHomotopyInverse_chainComplex (f := (0 : Z ⟶ (M.vertex x).obj)) (g := 0)
    ⟨.ofEq (hZ.eq_of_src _ _)⟩ ⟨(Homotopy.ofEq zero_comp).trans H.symm⟩

/-- Let `Q` hold for a zero complex and be closed under mapping cones. Then the cofiber of an edge
is isomorphic, in the homotopy category of the nerve, to every mapping cone of the chain map of the
edge. -/
theorem exists_iso_of_isCofiberSequence [HasFiniteBiproducts A]
    (hz : ∃ Z, Limits.IsZero Z ∧ Q Z)
    (hc : ∀ {X Y K : ChainComplex A ℤ} {f : X ⟶ Y} {i : Y ⟶ K}
      {j : ∀ n : ℤ, X.X (n - 1) ⟶ K.X n}, IsMappingCone f i j → Q X → Q Y → Q K)
    {σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ M.toSSet} (hσ : IsCofiberSequence σ)
    {x y : M.toSSet _⦋0⦌} {E : M.toSSet.Edge x y}
    (hE : SSet.yonedaEquiv (squareTopEdge σ) = E.edge) {K : ChainComplex A ℤ}
    {i : (M.vertex y).obj ⟶ K} {j : ∀ n : ℤ, (M.vertex x).obj.X (n - 1) ⟶ K.X n}
    (h : IsMappingCone (M.edgeEquivFullChainMap x y E).hom i j) :
    ∃ k : M.toSSet _⦋0⦌, (M.vertex k).obj = K ∧
      Nonempty (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) ≅
        SSet.HomotopyCategory.mk k) := by
  have := M.quasicategory
  have := hasBinaryBiproducts_of_finite_biproducts A
  have := hasZeroObject_of_hasFiniteBiproducts A
  obtain ⟨C, i₀, j₀, h₀⟩ := exists_isMappingCone (𝟙 (M.vertex x).obj)
  obtain ⟨g, -, sq⟩ := h₀.exists_isPushout h
  let C' : Q.FullSubcategory := ⟨C, hc h₀ (M.vertex x).property (M.vertex x).property⟩
  let K' : Q.FullSubcategory := ⟨K, hc h (M.vertex x).property (M.vertex y).property⟩
  let f := M.edgeEquivFullChainMap x y E
  let i' : M.vertex y ⟶ K' := ObjectProperty.homMk i
  let i₀' : M.vertex x ⟶ C' := ObjectProperty.homMk i₀
  let g' : C' ⟶ K' := ObjectProperty.homMk g
  have sq' : CommSq f i₀' i' g' := ⟨ObjectProperty.hom_ext _ sq.w⟩
  let τ := M.square (fullChainComplexUnderlyingCategory Q) sq'
  let t : ((Δ[1] : SSet.{max u v}) ⊗ Δ[1]) _⦋2⦌ :=
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 1),
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0))
  have ht : (M.equiv 2 (τ.app (op ⦋2⦌) t)).1 =
    ofComposableArrows fullChainMapEquivZeroCycles (ComposableArrows.mk₂ f i') :=
      (M.equiv_square_triangles (fullChainComplexUnderlyingCategory Q) sq').1
  have hτ : IsCofiberSequence τ := by
    refine ⟨M.isZero_of_homotopy_id_zero_of_property hz ?_,
      M.isPushoutSquare_square_of_left _ _ (isMappingPushout sq' sq) fun L p y => ?_⟩
    · rw [M.vertex_square_zero_one (fullChainComplexUnderlyingCategory Q) sq']
      exact h₀.nonempty_homotopy_id_zero
    · obtain ⟨x, hx⟩ := moduleComplexPrecomp_f_surjective L.obj i₀ h₀.exists_retraction p y
      exact ⟨x, funext fun n =>
        (comp_chainMapEquivZeroCycles_right i₀ x n).trans (congrFun hx n)⟩
  refine ⟨τ.app (op ⦋0⦌) (squareShapeVertex 1 1), ?_, hσ.nonempty_iso hτ
    (SSet.yonedaEquiv.injective (hE.trans (M.edge_injective ?_)))⟩
  · exact congrArg (fun L : Q.FullSubcategory => L.obj)
      (M.vertex_ofDiagram (fullChainComplexUnderlyingCategory Q) _ _)
  · have e : SSet.yonedaEquiv (squareTopEdge τ) = M.toSSet.δ 2 (τ.app (op ⦋2⦌) t) := by
      refine Eq.trans ?_ (NatTrans.naturality_apply τ (SimplexCategory.δ 2).op t)
      refine congrArg (τ.app (op ⦋1⦌)) (Prod.ext ?_ ?_) <;>
        exact SSet.stdSimplex.ext _ _ (by decide)
    rw [e]
    refine (edge_eq_cycle E).trans (Eq.symm ((M.edge_δ_of_triangle_eq _ _ _ _ _ _ _ _ rfl).1.trans
      ((congrArg (fun x : (fullChainComplexDGCategory Q).Family 2 =>
        (⟨x.1 0, x.1 1, x.2 {0, 1} hasEnds_zero_one⟩ :
          Σ X Y, ((fullChainComplexDGCategory Q).Map X Y).X 0)) ht).trans ?_)))
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
    rw [← fullChainMapEquivZeroCycles_edgeEquivFullChainMap]
    exact ofComposableArrows_pair fullChainMapEquivZeroCycles (ComposableArrows.mk₂ f i')
      hasEnds_zero_one

end HigherAlgebra.DGCategory.NerveModel
