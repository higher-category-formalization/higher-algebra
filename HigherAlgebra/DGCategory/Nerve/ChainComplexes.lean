module

public import HigherAlgebra.DGCategory.ChainComplexes
public import HigherAlgebra.DGCategory.Nerve.Edges
public import HigherAlgebra.DGCategory.Nerve.OrdinaryNerve
public import HigherAlgebra.DGCategory.Nerve.Quasicategory

/-!
# The quasicategory of chain complexes

Let `A` be a preadditive category. We describe the low simplices of the differential graded nerve
of the category of chain complexes in `A`. The vertices are the chain complexes. The edges from `X`
to `Y` are the chain maps `X ⟶ Y`. Two edges are homotopic exactly when the chain maps are chain
homotopic.

The proof uses the description of edges by cycles of degree `0`, which are the chain maps. A
homotopy of edges is an element of degree `1` whose differential is the difference of the two chain
maps. We write out this condition in each degree.

We also write out coherence and the action of monotone maps for families of chain complexes in each
degree.
-/

@[expose] public section

open CategoryTheory Finset
open scoped Simplicial

universe v u

namespace HigherAlgebra

open MappingComplex DGCategory DGNerve

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- Two chain maps are homotopic exactly when there are maps `h n : X.X n ⟶ Y.X (n + 1)` with
`d h + h d = f - g` in each degree. -/
theorem nonempty_homotopy_iff_exists_family {X Y : ChainComplex A ℤ} (f g : X ⟶ Y) :
    Nonempty (Homotopy f g) ↔ ∃ h : ∀ n : ℤ, X.X n ⟶ Y.X (n + 1), ∀ n : ℤ,
      h n ≫ Y.d (n + 1) n +
        X.d n (n - 1) ≫ h (n - 1) ≫ (Y.XIsoOfEq (sub_add_cancel n 1)).hom = f.f n - g.f n := by
  rw [(Homotopy.equivSubZero (f := f) (g := g)).nonempty_congr,
    ← exists_differential_eq_ofHom_iff (zero_add 1)]
  refine exists_congr fun h => funext_iff.trans (forall_congr' fun n => ?_)
  rw [← cancel_mono (Y.XIsoOfEq (add_zero n).symm).hom, ofHom_apply]
  refine Eq.congr_left ?_
  simp [differential, entry]

/-- The chain maps between two complexes are the cycles of degree `0`. -/
noncomputable def chainMapEquivZeroCycles {X Y : ChainComplex A ℤ} : (X ⟶ Y) ≃
    {f : ((chainComplexDGCategory A).Map X Y).X 0 //
      ((chainComplexDGCategory A).Map X Y).d 0 (-1) f = 0} :=
  Equiv.ofBijective (fun f => ⟨ofHom f, (moduleComplex_d_apply (neg_add_cancel 1) _).trans
      ((differential_eq_zero_iff_exists_ofHom _ _).2 ⟨f, rfl⟩)⟩)
    ⟨fun _ _ h => ofHom_injective (congrArg Subtype.val h), fun x =>
      ((differential_eq_zero_iff_exists_ofHom _ _).1
        ((moduleComplex_d_apply (neg_add_cancel 1) _).symm.trans x.2)).imp
          fun _ h => Subtype.ext h⟩

/-- The cycle of an identity is the identity. -/
theorem chainMapEquivZeroCycles_id (X : ChainComplex A ℤ) :
    (chainMapEquivZeroCycles (𝟙 X)).1 = (chainComplexDGCategory A).one X :=
  ofHom_id X

/-- The cycle of a composite is the composite of the cycles. -/
theorem chainMapEquivZeroCycles_comp {X Y Z : ChainComplex A ℤ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (chainMapEquivZeroCycles (f ≫ g)).1 = (chainComplexDGCategory A).comp (add_zero 0)
      (chainMapEquivZeroCycles g).1 (chainMapEquivZeroCycles f).1 :=
  ofHom_comp f g

/-- The difference of the cycles of two chain maps is a boundary exactly when the chain maps are
homotopic. -/
theorem exists_d_eq_chainMapEquivZeroCycles_sub_iff {X Y : ChainComplex A ℤ} (f g : X ⟶ Y) :
    (∃ z : ((chainComplexDGCategory A).Map X Y).X 1, ((chainComplexDGCategory A).Map X Y).d 1 0 z =
        (chainMapEquivZeroCycles f).1 - (chainMapEquivZeroCycles g).1) ↔
      Nonempty (Homotopy f g) := by
  rw [(Homotopy.equivSubZero (f := f) (g := g)).nonempty_congr,
    ← exists_differential_eq_ofHom_iff (zero_add 1)]
  refine exists_congr fun z => ?_
  rw [map_sub]
  exact Eq.congr_left (moduleComplex_d_apply (zero_add 1) z)

private theorem sum_zsmul_apply {X Y : ChainComplex A ℤ} {p : ℤ} {ι : Type*} (s : Finset ι)
    (c : ι → ℤ) (f : ι → ((chainComplexDGCategory A).Map X Y).X p) (k : ℤ) :
    (∑ i ∈ s, c i • f i : ((chainComplexDGCategory A).Map X Y).X p) k =
      ∑ i ∈ s, c i • (f i : MappingComplex.Family X Y p) k := by
  let ev : ((chainComplexDGCategory A).Map X Y).X p →+ (X.X k ⟶ Y.X (k + p)) :=
    Pi.evalAddMonoidHom (fun k => X.X k ⟶ Y.X (k + p)) k
  exact (map_sum ev _ _).trans (sum_congr rfl fun i _ => map_zsmul ev _ _)

/-- Coherence of a family of chain complexes, in each degree. -/
theorem isCoherent_chainComplexDGCategory_iff {n : ℕ} (x : (chainComplexDGCategory A).Family n) :
    (chainComplexDGCategory A).IsCoherent x ↔
      ∀ (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) (h : HasEnds I a b m) (k : ℤ),
        differential (sub_add_cancel m 1) (x.2 I h : MappingComplex.Family (x.1 a) (x.1 b) m) k =
          ∑ i : {i // i ∈ I ∧ a < i ∧ i < b}, (-1 : ℤ) ^ #{j ∈ I | i.1 < j} •
            ((x.2 (I.erase i) (by grind : HasEnds _ a b (m - 1)) :
                MappingComplex.Family (x.1 a) (x.1 b) (m - 1)) k -
              MappingComplex.compose (h.degree_add (i := i.1) (by grind))
                (x.2 {j ∈ I | i.1 ≤ j} (by grind : HasEnds _ i b _))
                (x.2 {j ∈ I | j ≤ i.1} (by grind : HasEnds _ a i _)) k) := by
  refine forall₅_congr fun I a b m h => ?_
  rw [← funext_iff]
  refine Eq.congr (moduleComplex_d_apply (sub_add_cancel m 1) _) (funext fun k => ?_)
  exact sum_zsmul_apply _ _ _ k

private theorem cast_one_apply {ι : Type*} (X : ι → ChainComplex A ℤ) {a b : ι} (h : a = b)
    (e : (((chainComplexDGCategory A).Map (X a) (X a)).X 0 : Type v) =
      ((chainComplexDGCategory A).Map (X a) (X b)).X 0) :
    cast e ((chainComplexDGCategory A).one (X a)) =
      (fun k => eqToHom (by rw [h, add_zero]) : MappingComplex.Family (X a) (X b) 0) := by
  subst h
  rfl

open Classical in
/-- The action of a monotone map on a family of chain complexes, in each degree. -/
theorem pullback_chainComplexDGCategory {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1))
    (x : (chainComplexDGCategory A).Family n) :
    (chainComplexDGCategory A).pullback α x =
      ⟨fun j => x.1 (α j), fun J {a b} {q} h =>
        if hα : Set.InjOn α J then x.2 (J.image α) (h.image α hα)
        else if hJ : #J = 2 ∧ α a = α b then
          (fun k => eqToHom (by simp only [hJ.2, show q = 0 by grind, add_zero]) :
            MappingComplex.Family (x.1 (α a)) (x.1 (α b)) q)
        else 0⟩ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext J a b q h
  refine dite_congr rfl (fun _ => rfl) fun _ => dite_congr rfl (fun hJ => ?_) fun _ => rfl
  obtain rfl : q = 0 := by grind
  exact cast_one_apply _ hJ.2 _

/-- The family of a chain of chain maps, in each degree. -/
theorem ofComposableArrows_chainMapEquivZeroCycles {n : ℕ}
    (F : ComposableArrows (ChainComplex A ℤ) n) :
    ofComposableArrows (D := chainComplexDGCategory A) chainMapEquivZeroCycles F =
      ⟨F.obj, fun I {a b} {m} h k =>
        if hI : #I = 2 then
          (F.map (homOfLE h.2.2.1.le)).f k ≫ ((F.obj b).XIsoOfEq (by grind)).hom
        else 0⟩ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext I a b m h k
  have hc := h.2.2.2.2
  by_cases hI : #I = 2
  · obtain rfl : m = 0 := by lia
    refine (congrFun (ofComposableArrows_pair _ F h) k).trans ?_
    dsimp only
    rw [dite_eq_left hI]
    rfl
  · refine (congrFun (ofComposableArrows_eq_zero _ F h (by lia)) k).trans ?_
    dsimp only
    rw [dite_eq_right hI]
    rfl

namespace DGCategory.NerveModel

variable (M : (chainComplexDGCategory A).NerveModel)

/-- The edges of the nerve between two vertices are the chain maps between their complexes. -/
noncomputable def edgeEquivChainMap (x y : M.toSSet _⦋0⦌) :
    M.toSSet.Edge x y ≃ (M.vertex x ⟶ M.vertex y) :=
  (Equiv.ofBijective _ (cycle_bijective x y)).trans chainMapEquivZeroCycles.symm

variable {M}

/-- The cycle of an edge is that of its chain map. -/
theorem chainMapEquivZeroCycles_edgeEquivChainMap {x y : M.toSSet _⦋0⦌} (E : M.toSSet.Edge x y) :
    chainMapEquivZeroCycles (M.edgeEquivChainMap x y E) = cycle E :=
  chainMapEquivZeroCycles.apply_symm_apply _

/-- The family of an edge is the family of its chain map. -/
theorem equiv_edge_eq_ofComposableArrows {x y : M.toSSet _⦋0⦌} (E : M.toSSet.Edge x y) :
    (M.equiv 1 E.edge).1 = ofComposableArrows chainMapEquivZeroCycles
      (ComposableArrows.mk₁ (M.edgeEquivChainMap x y E)) := by
  refine edgeData_bijective.1 ((edge_eq_cycle E).trans ?_)
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
  rw [← chainMapEquivZeroCycles_edgeEquivChainMap]
  exact (ofComposableArrows_pair _ (ComposableArrows.mk₁ (M.edgeEquivChainMap x y E))
    hasEnds_edge).symm

/-- Two edges are homotopic exactly when their chain maps are chain homotopic. -/
theorem nonempty_compStruct_id_iff_nonempty_homotopy {x y : M.toSSet _⦋0⦌}
    (E E' : M.toSSet.Edge x y) : Nonempty (E.CompStruct (.id y) E') ↔
      Nonempty (Homotopy (M.edgeEquivChainMap x y E) (M.edgeEquivChainMap x y E')) := by
  rw [nonempty_compStruct_id_iff, ← exists_d_eq_chainMapEquivZeroCycles_sub_iff,
    chainMapEquivZeroCycles_edgeEquivChainMap, chainMapEquivZeroCycles_edgeEquivChainMap]

variable (M) in
/-- The differential graded nerve of the category of chain complexes is a quasicategory. Its
vertices are the chain complexes, its edges are the chain maps, and two edges are homotopic exactly
when the chain maps are chain homotopic. -/
theorem quasicategory_and_edges_of_chainComplexes : M.toSSet.Quasicategory ∧
    Function.Bijective M.vertex ∧
      ∀ x y : M.toSSet _⦋0⦌, ∃ φ : M.toSSet.Edge x y ≃ (M.vertex x ⟶ M.vertex y),
        (∀ E, (M.equiv 1 E.edge).1 =
          ofComposableArrows chainMapEquivZeroCycles (ComposableArrows.mk₁ (φ E))) ∧
        ∀ E E', Nonempty (E.CompStruct (.id y) E') ↔ Nonempty (Homotopy (φ E) (φ E')) :=
  ⟨M.quasicategory, M.vertex_bijective, fun x y => ⟨M.edgeEquivChainMap x y,
    equiv_edge_eq_ofComposableArrows, nonempty_compStruct_id_iff_nonempty_homotopy⟩⟩

end DGCategory.NerveModel

end HigherAlgebra
