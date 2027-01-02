module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter1.IntervalEndomorphisms
import HigherToposTheory.Chapter3.CocartesianSliceExponentials

/-!
# A cylinder in a Cartesian fibration over the interval

Let `p : V ⟶ Δ[1]` be a Cartesian fibration and let `c : Z × Δ[1] ⟶ V` be a map over `Δ[1]` that
sends the edges in the direction of `Δ[1]` to Cartesian edges. Suppose that `c` identifies `Z` with
the fiber over `1`. Then `V` is categorically equivalent to the simplicial set that is obtained from
`Z × Δ[1]` and the fiber over `0` by gluing along `Z × {0}`. This is the description of Cartesian
fibrations over a simplex by mapping simplices, in the case of the interval.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCartesianEdge IsCartesianFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

open HigherToposTheory in
private def diagram {F Z : SSet.{u}} (g : Z ⟶ F) : (Fin (1 + 1))ᵒᵖ ⥤ SSet.{u} :=
  (ComposableArrows.mk₁ g.op).leftOp

private theorem vertexMap_eq (i : Fin 2) :
    HigherToposTheory.cartesianMappingSimplexVertexMap i =
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  apply SSet.yonedaEquiv.injective
  ext x
  rfl

open HigherToposTheory in
/-- The inclusion of the fiber over a vertex of the mapping simplex. -/
private noncomputable def fiberIn {F Z : SSet.{u}} (g : Z ⟶ F) (i : Fin (1 + 1)) :
    (diagram g).obj (op i) ⟶ cartesianMappingSimplex (diagram g) :=
  (cartesianMappingSimplexVertexFiberIso (diagram g) i).inv ≫ pullback.fst _ _

private theorem fiberIn_app {F Z : SSet.{u}} (g : Z ⟶ F) (i : Fin (1 + 1)) (d : SimplexCategoryᵒᵖ)
    (x : ((diagram g).obj (op i)).obj d) :
    (fiberIn g i).app d x = ⟨SimplexCategory.const d.unop ⦋1⦌ i, x⟩ :=
  HigherToposTheory.cartesianMappingSimplexVertexFiberIso_inv_fst_app _ _ _ _

open HigherToposTheory in
/-- The cylinder on `Z` in the mapping simplex of `g`. -/
private def cylinderIn {F Z : SSet.{u}} (g : Z ⟶ F) :
    Z ⊗ Δ[1] ⟶ cartesianMappingSimplex (diagram g) :=
  cartesianMappingSimplexFinalProductMap (diagram g)

/-- The fiber over `0` in the mapping simplex of `g`. -/
private noncomputable def zeroIn {F Z : SSet.{u}} (g : Z ⟶ F) :
    F ⟶ HigherToposTheory.cartesianMappingSimplex (diagram g) :=
  fiberIn g 0

private theorem cylinderIn_app {F Z : SSet.{u}} (g : Z ⟶ F) (i : Fin (1 + 1))
    (d : SimplexCategoryᵒᵖ) (x : Z.obj d) :
    (lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ cylinderIn g).app d x =
      ⟨SimplexCategory.const d.unop ⦋1⦌ i,
        ((diagram g).map (homOfLE (Fin.le_last i)).op).app d x⟩ :=
  HigherToposTheory.cartesianMappingSimplexFinalProductMap_app (diagram g) d x _

open HigherToposTheory in
private theorem fiberIn_projection {F Z : SSet.{u}} (g : Z ⟶ F) (i : Fin (1 + 1)) :
    fiberIn g i ≫ cartesianMappingSimplexProjection (diagram g) =
      SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  rw [fiberIn, Category.assoc, pullback.condition]
  exact (congrArg (_ ≫ _ ≫ ·) (vertexMap_eq i)).trans (by rw [SSet.comp_const, SSet.comp_const])

private theorem comp_zeroIn {F Z : SSet.{u}} (g : Z ⟶ F) :
    g ≫ zeroIn g =
      lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ cylinderIn g := by
  ext d x
  exact (fiberIn_app g 0 d (g.app d x)).trans (cylinderIn_app g 0 d x).symm

private theorem map_last {F Z : SSet.{u}} (g : Z ⟶ F) (k : Fin (1 + 1)) (hk : k = Fin.last 1)
    (d : SimplexCategoryᵒᵖ) (x : ((diagram g).obj (op k)).obj d) :
    ∃ x' : Z.obj d, ((diagram g).map (homOfLE (Fin.le_last k)).op).app d x' = x := by
  subst hk
  exact ⟨x, ConcreteCategory.congr_hom (congrArg (fun f ↦ NatTrans.app f d)
    ((diagram g).map_id (op (Fin.last 1)))) x⟩

private theorem fiberIn_last {F Z : SSet.{u}} (g : Z ⟶ F) :
    fiberIn g (Fin.last 1) =
      lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ cylinderIn g := by
  ext d x
  refine (fiberIn_app g (Fin.last 1) d x).trans (Eq.trans ?_ (cylinderIn_app g 1 d x).symm)
  refine congrArg (Sigma.mk _) ?_
  exact (ConcreteCategory.congr_hom (congrArg (fun f ↦ NatTrans.app f d)
    ((diagram g).map_id (op (Fin.last 1)))) x).symm

open HigherToposTheory in
private theorem isPushout_diagram {F Z : SSet.{u}} (g : Z ⟶ F) :
    IsPushout g (lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (zeroIn g)
      (cylinderIn g) := by
  let j : (Δ[0] : SSet.{u}) ⟶ Δ[1] := cartesianMappingSimplexVertexMap 0
  have : Mono j := stdSimplex.isTerminalObj₀.mono_from _
  have h := CocartesianSliceExponentials.isPushout_finalProductRestriction (diagram g) j (by
    rintro ⟨d⟩ (z : (Δ[1] : SSet.{u}) _⦋d.len⦌) hz
    refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋0⦌ 0), ?_⟩
    have h (k) : z k = 0 := by
      have h₁ : z k ≠ Fin.last 1 := fun h ↦ Finset.mem_compl.1
        ((stdSimplex.mem_face_iff _ _).1 hz k) (Finset.mem_singleton.2 h)
      exact (Fin.exists_fin_two.1 ⟨z k, rfl⟩).resolve_right h₁
    refine stdSimplex.ext _ _ fun k ↦ ?_
    exact (h k).symm)
  let e₁ : Z ≅ Z ⊗ Δ[0] :=
    { hom := lift (𝟙 Z) (stdSimplex.isTerminalObj₀.from Z)
      inv := fst _ _
      hom_inv_id := lift_fst _ _
      inv_hom_id := CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp])
        (stdSimplex.isTerminalObj₀.hom_ext _ _) }
  have h₁ : e₁.hom ≫ (Z ◁ j) = lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerLeft_fst, lift_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd, lift_snd_assoc]
      exact (congrArg (_ ≫ ·) (vertexMap_eq 0)).trans (SSet.comp_const _ _)
  refine h.of_iso' e₁ (cartesianMappingSimplexVertexFiberIso (diagram g) 0).symm (.refl _)
    (.refl _) ?_ ?_ ?_ ?_
  · rw [← cancel_mono (pullback.fst _ _), Category.assoc, Category.assoc,
      CocartesianSliceExponentials.finalProductRestriction_fst]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans (comp_zeroIn g).symm
  · exact h₁.trans (Category.id_comp _).symm
  · exact (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

open HigherToposTheory in
private theorem marked_cases {F Z : SSet.{u}} (g : Z ⟶ F)
    {e : (Δ[1] : SSet.{u}) ⟶ cartesianMappingSimplex (diagram g)}
    (he : e ∈ cartesianMappingSimplexMarkedEdges (diagram g)) :
    (∃ v : F _⦋0⦌, e = SSet.const v ≫ zeroIn g) ∨
      ∃ (v : Z _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ Δ[1]),
        e = lift (SSet.const v) f ≫ cylinderIn g := by
  obtain ⟨⟨f, x⟩, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  have hx := (cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm _ f x).1 he
  obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.surjective x
  obtain ⟨v, rfl⟩ := (isDegenerateEdge_iff_mem_degenerate _).2 hx
  obtain hf | hf := Fin.exists_fin_two.1 ⟨mappingSimplexLastVertex f, rfl⟩
  · obtain rfl : f = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 := by
      ext k
      have := f.toOrderHom.monotone (Fin.le_last k)
      exact congrArg Fin.val (le_antisymm (this.trans (le_of_eq hf)) (Fin.zero_le _))
    exact Or.inl ⟨v, SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      ((SSet.yonedaEquiv_comp _ _).trans (fiberIn_app g 0 _ _)).symm)⟩
  · obtain ⟨v', rfl⟩ := map_last g (mappingSimplexLastVertex f) hf _ v
    refine Or.inr ⟨v', stdSimplex.map f, SSet.yonedaEquiv.injective
      ((Equiv.apply_symm_apply _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm))⟩
    have h₁ := cartesianMappingSimplexFinalProductMap_app (diagram g) (op ⦋1⦌)
      (SSet.yonedaEquiv (SSet.const v')) (stdSimplex.objEquiv.symm f)
    have h₂ : SSet.yonedaEquiv (stdSimplex.map f) = stdSimplex.objEquiv.symm f := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      rfl
    have h₃ : SSet.yonedaEquiv (lift (SSet.const v') (stdSimplex.map f)) =
        (SSet.yonedaEquiv (SSet.const v'), stdSimplex.objEquiv.symm f) :=
      Prod.ext rfl h₂
    have h₄ {A B : SSet.{u}} (h : A ⟶ B) (v : A _⦋0⦌) :
        SSet.yonedaEquiv (SSet.const (h.app _ v)) =
          h.app _ (SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u}) ⟶ A)) := by
      rw [← SSet.yonedaEquiv_comp, SSet.const_comp]
    exact ((congrArg (Sigma.mk f) (h₄ _ v')).trans h₁.symm).trans
        (congrArg ((cylinderIn g).app (op ⦋1⦌)) h₃.symm)

private theorem isIso_of_fst {V A : SSet.{u}} {p : V ⟶ Δ[1]} {v w : (Δ[0] : SSet.{u}) ⟶ Δ[1]}
    (h : v = w) {a : A ⟶ V} {t : A ⟶ Δ[0]} (sq : IsPullback a t p w) {k : A ⟶ pullback p v}
    (hk : k ≫ pullback.fst p v = a) : IsIso k := by
  subst h
  have : k = sq.isoPullback.hom := pullback.hom_ext (by rw [hk, sq.isoPullback_hom_fst])
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact this ▸ inferInstance

variable {V Z F : SSet.{u}} {p : V ⟶ Δ[1]}

/-- The composition of a Cartesian edge with a self-map of the interval is Cartesian. -/
private theorem isCartesianEdge_comp [InnerFibration p]
    {e : (Δ[1] : SSet.{u}) ⟶ V} (he : IsCartesianEdge p e) (f : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    IsCartesianEdge p (f ≫ e) := by
  obtain rfl | ⟨i, rfl⟩ := HigherToposTheory.stdSimplex_one_edge_eq_id_or_const f
  · rwa [Category.id_comp]
  · rw [SSet.const_comp]
    have : (Δ[1] : SSet.{u}).Quasicategory := HigherToposTheory.quasicategory_stdSimplex 1
    exact HigherToposTheory.isPCartesianEdge_const p _

/-- Let `p : V ⟶ Δ[1]` be a Cartesian fibration with fiber `F` over `0`. Let `c : Z × Δ[1] ⟶ V` be a
map over `Δ[1]` that is a Cartesian edge at every vertex of `Z` and that identifies `Z` with the
fiber over `1`, and let `g : Z ⟶ F` be its restriction to `Z × {0}`. Then the map to `V` from the
mapping cylinder of `g`, which is given by `c` and the inclusion of `F`, is a categorical
equivalence. -/
theorem exists_cylinderPushout (hp : IsCartesianFibration p) {c : Z ⊗ Δ[1] ⟶ V}
    (hc : c ≫ p = snd _ _)
    (hcart : ∀ z : Z _⦋0⦌, IsCartesianEdge p (lift (SSet.const z) (𝟙 _) ≫ c))
    {i : F ⟶ V} {t : F ⟶ Δ[0]} (sq : IsPullback i t p (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
    {t' : Z ⟶ Δ[0]} (sq' : IsPullback (lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ c) t'
      p (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
    {g : Z ⟶ F} (hg : g ≫ i = lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ c) :
    ∃ (P : SSet.{u}) (a : F ⟶ P) (b : Z ⊗ Δ[1] ⟶ P) (q : P ⟶ V),
      IsPushout g (lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) a b ∧
        a ≫ q = i ∧ b ≫ q = c ∧ categoricalEquivalences q := by
  have po := isPushout_diagram g
  let q := po.desc i c hg
  have hover : q ≫ p = HigherToposTheory.cartesianMappingSimplexProjection (diagram g) := by
    refine po.hom_ext ?_ ?_
    · rw [po.inl_desc_assoc, sq.w, SSet.comp_const]
      exact (fiberIn_projection g 0).symm
    · rw [po.inr_desc_assoc, hc]
      exact (HigherToposTheory.cartesianMappingSimplexFinalProductMap_projection (diagram g)).symm
  refine ⟨_, _, _, q, po, po.inl_desc _ _ _, po.inr_desc _ _ _, ?_⟩
  refine HigherToposTheory.categoricalEquivalence_cartesianMappingSimplexQuasiEquivalence
    (p := p) ⟨(HigherToposTheory.isCartesianFibration_iff_shared _).1 hp, hover, ?_, ?_⟩
  · intro e he
    obtain ⟨v, rfl⟩ | ⟨v, f, rfl⟩ := marked_cases g he
    · rw [Category.assoc, po.inl_desc, SSet.const_comp]
      have := hp.innerFibration
      have : (Δ[1] : SSet.{u}).Quasicategory := HigherToposTheory.quasicategory_stdSimplex 1
      exact HigherToposTheory.isPCartesianEdge_const p _
    · have := hp.innerFibration
      have h := isCartesianEdge_comp (hcart v) f
      rwa [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id,
        ← po.inr_desc i c hg, ← Category.assoc] at h
  · intro k
    obtain rfl | rfl := Fin.exists_fin_two.1 ⟨k, rfl⟩
    · have h := HigherToposTheory.cartesianMappingSimplexFiberComparison_fst (diagram g) p q
        hover 0
      have := isIso_of_fst (vertexMap_eq 0) sq (h.trans ((Category.assoc _ _ _).symm.trans
        (po.inl_desc _ _ _)))
      exact @MorphismProperty.of_isIso _ _ categoricalEquivalences _ _ _ _ _ this
    · have h := HigherToposTheory.cartesianMappingSimplexFiberComparison_fst (diagram g) p q
        hover 1
      have := isIso_of_fst (vertexMap_eq 1) sq' (h.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ q) (fiberIn_last g)).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (po.inr_desc _ _ _))))))
      exact @MorphismProperty.of_isIso _ _ categoricalEquivalences _ _ _ _ _ this

end HigherAlgebra.Quasicategory
