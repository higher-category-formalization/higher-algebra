module

public import HigherAlgebra.DGCategory.CoherentNerve
public import HigherAlgebra.DGCategory.Nerve.FullChainComplexes
public import HigherAlgebra.DoldKan.MappingSpaceFamilies
public import HigherAlgebra.Homology.NonnegativeComplexes
import HigherAlgebra.DoldKan.NormalizedFamiliesFunctor
import HigherAlgebra.DoldKan.QuasiInverseAdjunction

/-!
# The Dold–Kan functor on mapping spaces

Let `A` be an additive category. The Dold–Kan construction `Γ₀` sends chain complexes in degrees
`≥ 0` to simplicial objects of `A`. We extend it to a functor of simplicial categories.

Let `M` and `N` be complexes in degrees `≥ 0`, and let `s` be an `m`-simplex of the simplicial set
of normalized families in the mapping complex of `M` and `N`. The projections from `Γ₀ M` to `M`
form a normalized family `projectionFamily M m` in the complex of maps from `(Γ₀ M)_m` to `M`. The
product of `s` with this family is a normalized family in the complex of maps from `(Γ₀ M)_m` to
`N`. Its top value is a map from `(Γ₀ M)_m` to `N_m`. These maps form the family
`enrichedFamily M N`, and `enrichedMap M N` is the corresponding map to the mapping space from
`Γ₀ M` to `Γ₀ N`.

The associativity of the product of families shows that these maps respect the composition. So for
each model `S` of the simplicial category of complexes there is a simplicial functor
`enrichedFunctor S`. We give a formula for its values with the chains of simplices
(`enrichedFunctor_map_app`), which determines the functor (`eq_enrichedFunctor_map`). On chain maps
it is the ordinary Dold–Kan functor (`eHomEquiv_enrichedFunctor_map`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite AlgebraicTopology.DoldKan
open HigherAlgebra.Homology HigherAlgebra.MappingComplex
open HigherToposTheory.ChainComplexMappingComposition (front back)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DoldKan

variable {A : Type u} [Category.{v} A] [Preadditive A]

section Evaluation

/-- The complex of maps from an object `Z` to a chain complex. -/
def objectMaps (Z : A) (M : ChainComplex A ℤ) : ChainComplex (ModuleCat.{v} ℤ) ℤ where
  X q := ModuleCat.of ℤ (Z ⟶ M.X q)
  d p q := ModuleCat.ofHom (Preadditive.rightComp Z (M.d p q)).toIntLinearMap
  shape p q h := by rw [M.shape p q h]; ext; exact comp_zero
  d_comp_d' p q r _ _ := by
    ext z
    exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (M.d_comp_d p q r)).trans comp_zero)

/-- A map to a chain complex followed by a family of morphisms. -/
def objectMapsPairing (Z : A) (M N : ChainComplex A ℤ) :
    ComplexPairing (moduleComplex M N) (objectMaps Z M) (objectMaps Z N) := fun p q r h =>
  LinearMap.mk₂ ℤ (fun (f : Family M N p) (z : Z ⟶ M.X q) => z ≫ entry f q r (by lia))
    (fun f f' z => (congrArg (z ≫ ·) (entry_add f f' q r _)).trans (Preadditive.comp_add ..))
    (fun c f z => by
      refine Eq.trans ?_ (Preadditive.comp_zsmul _ _ _)
      exact congrArg (z ≫ ·) (Preadditive.zsmul_comp _ _ _))
    (fun f z z' => Preadditive.add_comp _ _ _ _ _ _)
    (fun c f z => Preadditive.zsmul_comp _ _ _)

/-- The Leibniz rule for `objectMapsPairing`. -/
theorem isLeibniz_objectMapsPairing (Z : A) (M N : ChainComplex A ℤ) :
    (objectMapsPairing Z M N).IsLeibniz := fun p q r h f z => by
  have hd := entry_differential (sub_add_cancel p 1) f q (r - 1) r (q - 1) (by lia) (by lia) rfl
  refine Eq.trans (Eq.trans (Category.assoc _ _ _) ?_) (congrArg₂ (fun g y => z ≫ entry g q (r - 1)
    (by lia) + p.negOnePow • y) (moduleComplex_d_apply (sub_add_cancel p 1) f).symm
    (Category.assoc _ _ _).symm)
  refine (congrArg (z ≫ ·) (eq_add_of_sub_eq hd.symm)).trans ((Preadditive.comp_add ..).trans ?_)
  exact congrArg (_ + ·) (Preadditive.comp_zsmul _ _ _)

end Evaluation

section Family

/-- The Dold–Kan functor on the chain complexes in degrees `≥ 0`, indexed by the integers. -/
noncomputable abbrev nonnegativeΓ₀ (A : Type u) [Category.{v} A] [Preadditive A]
    [HasFiniteCoproducts A] : (nonnegative A).FullSubcategory ⥤ SimplicialObject A :=
  restrictNat A ⋙ Γ₀

variable [HasFiniteCoproducts A] {M N P : (nonnegative A).FullSubcategory}

/-- The projection from the Dold–Kan construction of `M` to the terms of `M`. -/
noncomputable def projection (M : (nonnegative A).FullSubcategory) (m : ℕ) :
    ((nonnegativeΓ₀ A).obj M) _⦋m⦌ ⟶ M.obj.X m :=
  (Normalization.gamma ((restrictNat A).obj M)).r.f m

/-- The projection kills degeneracies. -/
theorem σ_projection (M : (nonnegative A).FullSubcategory) (m : ℕ) (j : Fin (m + 1)) :
    ((nonnegativeΓ₀ A).obj M).σ j ≫ projection M (m + 1) = 0 :=
  (Normalization.gamma ((restrictNat A).obj M)).σ_r_f m j

/-- The projections of the restrictions of the identity of `Γ₀ M` in degree `m`. -/
noncomputable def projectionFamily (M : (nonnegative A).FullSubcategory) (m : ℕ) :
    SimplexFamily (objectMaps (((nonnegativeΓ₀ A).obj M) _⦋m⦌) M.obj) m :=
  fun l α => ((nonnegativeΓ₀ A).obj M).map α.op ≫ projection M l

/-- The family of projections is normalized. -/
theorem isNormalized_projectionFamily (M : (nonnegative A).FullSubcategory) (m : ℕ) :
    (projectionFamily M m).IsNormalized where
  eq_zero {l} α h := by
    cases l with
    | zero => exact (h fun a b _ => Subsingleton.elim (α := Fin 1) a b).elim
    | succ l =>
      obtain ⟨i, γ, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective α h
      rw [projectionFamily, op_comp, Functor.map_comp, Category.assoc]
      exact (congrArg (_ ≫ ·) (σ_projection M l i)).trans comp_zero
  d_succ {l} α := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Normalization.gamma ((restrictNat A).obj M)).r.comm (l + 1) l)).trans
      ?_
    rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq, Preadditive.sum_comp]
    refine (Preadditive.comp_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (congrArg (_ ≫ ·) (Preadditive.zsmul_comp _ _ _)).trans ?_
    refine (Preadditive.comp_zsmul _ _ _).trans (congrArg (_ • ·) ?_)
    rw [projectionFamily, op_comp, Functor.map_comp, Category.assoc]
    rfl
  d_zero α := (M.property (-1) (by lia)).eq_of_tgt _ _

private theorem map_prod_projectionFamily {m l : ℕ} (α : ⦋l⦌ ⟶ ⦋m⦌)
    (c : SimplexFamily (moduleComplex M.obj N.obj) m) :
    ((nonnegativeΓ₀ A).obj M).map α.op ≫ (SimplexFamily.prod (objectMapsPairing _ M.obj N.obj)
      (c.pullback α) (projectionFamily M l) l (𝟙 _) : _ ⟶ N.obj.X l) =
        SimplexFamily.prod (objectMapsPairing _ M.obj N.obj) c (projectionFamily M m) l α := by
  refine (Preadditive.comp_sum _ _ _).trans (Finset.sum_congr rfl fun p _ => ?_)
  change _ ≫ (_ ≫ projection M _) ≫ entry (c p ((front p ≫ 𝟙 _) ≫ α)) _ _ _ =
    (_ ≫ projection M _) ≫ entry (c p (front p ≫ α)) _ _ _
  rw [Category.comp_id, Category.comp_id, op_comp, Functor.map_comp, Category.assoc,
    Category.assoc, Category.assoc]

variable (M N) in
/-- The normalized family of maps that defines the Dold–Kan functor on mapping spaces. The value at
a simplex `s` is the product of the chains of `s` with the projections from `Γ₀ M` to `M`. This is
the composite of the Alexander–Whitney map with the evaluation. -/
noncomputable def enrichedFamily : MapFamily (normalizedFamilies (moduleComplex M.obj N.obj))
    ((nonnegativeΓ₀ A).obj M) ((restrictNat A).obj N) where
  val m s :=
    SimplexFamily.prod (objectMapsPairing _ M.obj N.obj) s.1 (projectionFamily M m) m (𝟙 _)
  σ_val m s j := by
    refine (map_prod_projectionFamily (SimplexCategory.σ j) s.1).trans ?_
    refine (s.2.prod (isLeibniz_objectMapsPairing _ _ _)
      (isNormalized_projectionFamily M m)).eq_zero _ fun h => ?_
    have := @h j.castSucc j.succ (by
      change j.predAbove j.castSucc = j.predAbove j.succ
      rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self])
    exact Fin.castSucc_lt_succ.ne this
  val_d m s := by
    refine ((s.2.prod (isLeibniz_objectMapsPairing _ _ _)
      (isNormalized_projectionFamily M (m + 1))).d_succ (𝟙 _)).trans ?_
    refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
    rw [Category.comp_id]
    exact (map_prod_projectionFamily (SimplexCategory.δ i) s.1).symm

variable (M N) in
/-- The Dold–Kan functor on the mapping spaces of normalized families. -/
noncomputable def enrichedMap : normalizedFamilies (moduleComplex M.obj N.obj) ⟶
    ((nonnegativeΓ₀ A).obj M ⟶[SSet.{v}] (nonnegativeΓ₀ A).obj N) :=
  (mapFamilyEquiv _ _ _).symm (enrichedFamily M N)

/-- The value of `enrichedMap` at the identity, followed by the projection. -/
theorem enrichedMap_app_id {m : ℕ} (s : (normalizedFamilies (moduleComplex M.obj N.obj)) _⦋m⦌) :
    (((enrichedMap M N).app (op ⦋m⦌) s).app (op ⦋m⦌) (𝟙 _) ≫ projection N m : _ ⟶ N.obj.X m) =
      SimplexFamily.prod (objectMapsPairing _ M.obj N.obj) s.1 (projectionFamily M m) m (𝟙 _) :=
  congrFun₂ (congrArg MapFamily.val ((mapFamilyEquiv _ _ _).apply_symm_apply
    (enrichedFamily M N))) m s

/-- The components of `enrichedMap`, followed by the projections. -/
theorem enrichedMap_app_app {n : ℕ} (s : (normalizedFamilies (moduleComplex M.obj N.obj)) _⦋n⦌)
    {m : ℕ} (x : ⦋m⦌ ⟶ ⦋n⦌) :
    (((enrichedMap M N).app (op ⦋n⦌) s).app (op ⦋m⦌) x.op ≫ projection N m : _ ⟶ N.obj.X m) =
      SimplexFamily.prod (objectMapsPairing _ M.obj N.obj) (s.1.pullback x)
        (projectionFamily M m) m (𝟙 _) := by
  refine Eq.trans ?_ (enrichedMap_app_id
    ((normalizedFamilies (moduleComplex M.obj N.obj)).map x.op s))
  refine congrArg (· ≫ projection N m) ?_
  have h' := ConcreteCategory.congr_hom ((enrichedMap M N).naturality x.op) s
  refine Eq.trans ?_ (congrArg (fun t => t.app (op ⦋m⦌) (𝟙 _)) h').symm
  exact congrArg (((enrichedMap M N).app (op ⦋n⦌) s).app (op ⦋m⦌)) (Category.comp_id _).symm

/-- The naturality of the components of `enrichedMap`. -/
theorem enrichedMap_app_map {m : ℕ} (s : (normalizedFamilies (moduleComplex M.obj N.obj)) _⦋m⦌)
    {l : ℕ} (α : ⦋l⦌ ⟶ ⦋m⦌) :
    (((enrichedMap M N).app (op ⦋m⦌) s).app (op ⦋m⦌) (𝟙 _) ≫ projectionFamily N m l α :
      _ ⟶ N.obj.X l) =
      SimplexFamily.prod (objectMapsPairing _ M.obj N.obj) s.1 (projectionFamily M m) l α := by
  have h := ((enrichedMap M N).app (op ⦋m⦌) s).naturality α.op (𝟙 _)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ projection N l) h.symm).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (map_prod_projectionFamily α s.1)
  refine Eq.trans ?_ (enrichedMap_app_app s α)
  exact congrArg (fun y => ((enrichedMap M N).app (op ⦋m⦌) s).app (op ⦋l⦌) y ≫ projection N l)
    (Category.id_comp α.op)

end Family

section Functor

open DGCategory

variable [HasFiniteCoproducts A] [EnrichedCategory SSet.{v} (nonnegative A).FullSubcategory]
  (S : (fullChainComplexDGCategory (nonnegative A)).SimplicialModel)

/-- The Dold–Kan functor as a simplicial functor on a simplicial category of chain complexes in
degrees `≥ 0`. -/
@[simps obj]
noncomputable def enrichedFunctor :
    EnrichedFunctor SSet.{v} (nonnegative A).FullSubcategory (SimplicialObject A) where
  obj := (nonnegativeΓ₀ A).obj
  map M N := (S.iso M N).hom ≫ enrichedMap M N
  map_id M := by
    refine mappingSpace_hom_ext fun m z => ?_
    refine (enrichedMap_app_id ((S.iso M M).hom.app (op ⦋m⦌) ((eId SSet.{v} M).app _ z))).trans ?_
    rw [S.iso_id]
    refine (congrFun₂ (SimplexFamily.unit_prod (b := objectMapsPairing _ M.obj M.obj)
      (e := identity M.obj) (fun q y => ?_) (projectionFamily M m)) m (𝟙 _)).trans ?_
    · exact (congrArg (y ≫ ·) (entry_identity q q _)).trans (Category.comp_id _)
    · exact congrArg (· ≫ projection M m) (((nonnegativeΓ₀ A).obj M).map_id _)
  map_comp M N P := by
    refine mappingSpace_hom_ext fun m z => ?_
    obtain ⟨f, g⟩ := z
    let F := (S.iso M N).hom.app (op ⦋m⦌) f
    let G := (S.iso N P).hom.app (op ⦋m⦌) g
    refine (enrichedMap_app_id
      ((S.iso M P).hom.app (op ⦋m⦌) ((eComp SSet.{v} M N P).app _ (f, g)))).trans ?_
    rw [S.iso_comp]
    refine (congrFun₂ (SimplexFamily.prod_assoc (b₃ := objectMapsPairing _ M.obj N.obj)
      (b₄ := objectMapsPairing _ N.obj P.obj) (fun p q r a c m h₁ h₂ h₃ h₄ x y z => ?_)
      G.1 F.1 (projectionFamily M m)) m (𝟙 _)).trans ?_
    · refine (congrArg (z ≫ ·) ((entry_compose h₁ x y r m (by lia)).trans
        (entry_comp x y r m c (by lia) (by lia)))).trans (Category.assoc _ _ _).symm
    · refine Eq.trans ?_ (Category.assoc (((enrichedMap M N).app (op ⦋m⦌) F).app (op ⦋m⦌) (𝟙 _))
        (((enrichedMap N P).app (op ⦋m⦌) G).app (op ⦋m⦌) (𝟙 _)) (projection P m)).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (enrichedMap_app_id G).symm)
      refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (Preadditive.comp_sum _ _ _).symm
      refine (congrArg (· ≫ entry (G.1 p (front p ≫ 𝟙 _)) (m - p : ℕ) m _)
        (enrichedMap_app_map F (back p ≫ 𝟙 _)).symm).trans (Category.assoc _ _ _)

/-- The components of the simplicial functor in terms of the chains of simplices. -/
theorem enrichedFunctor_map_app {M N : (nonnegative A).FullSubcategory} {n : ℕ}
    (s : (M ⟶[SSet.{v}] N) _⦋n⦌) {m : ℕ} (x : ⦋m⦌ ⟶ ⦋n⦌) :
    ((((enrichedFunctor S).map M N).app (op ⦋n⦌) s).app (op ⦋m⦌) x.op ≫ projection N m :
      _ ⟶ N.obj.X m) = ∑ p : Fin (m + 1), (((nonnegativeΓ₀ A).obj M).map (back p).op ≫
        projection M (m - p)) ≫ entry (M := M.obj) (N := N.obj)
          (S.chain ((M ⟶[SSet.{v}] N).map (front p ≫ x).op s)) (m - p : ℕ) m (by lia) := by
  refine (enrichedMap_app_app ((S.iso M N).hom.app (op ⦋n⦌) s) x).trans ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← S.iso_app_apply]
  change (((nonnegativeΓ₀ A).obj M).map (back p ≫ 𝟙 _).op ≫ _) ≫
    entry (((S.iso M N).hom.app (op ⦋n⦌) s).1 p ((front p ≫ 𝟙 _) ≫ x)) _ _ _ = _
  rw [Category.comp_id, Category.comp_id]

/-- A family of maps on mapping spaces is the one of `enrichedFunctor` if it satisfies the formula
`enrichedFunctor_map_app`. -/
theorem eq_enrichedFunctor_map {M N : (nonnegative A).FullSubcategory}
    {φ : (M ⟶[SSet.{v}] N) ⟶ ((nonnegativeΓ₀ A).obj M ⟶[SSet.{v}] (nonnegativeΓ₀ A).obj N)}
    (h : ∀ (m : ℕ) (s : (M ⟶[SSet.{v}] N) _⦋m⦌),
      ((φ.app (op ⦋m⦌) s).app (op ⦋m⦌) (𝟙 _) ≫ projection N m : _ ⟶ N.obj.X m) =
        ∑ p : Fin (m + 1), (((nonnegativeΓ₀ A).obj M).map (back p).op ≫ projection M (m - p)) ≫
          entry (M := M.obj) (N := N.obj) (S.chain ((M ⟶[SSet.{v}] N).map (front p).op s))
            (m - p : ℕ) m (by lia)) :
    φ = (enrichedFunctor S).map M N := by
  refine mappingSpace_hom_ext fun m s => (h m s).trans (Eq.symm ?_)
  refine (enrichedFunctor_map_app S s (𝟙 _)).trans (Finset.sum_congr rfl fun p _ => ?_)
  rw [Category.comp_id]

end Functor

/-- On chain maps the simplicial functor is the ordinary Dold–Kan functor. -/
theorem eHomEquiv_enrichedFunctor_map [HasFiniteCoproducts A]
    [SimplicialCategory (nonnegative A).FullSubcategory]
    (S : (fullChainComplexDGCategory (nonnegative A)).SimplicialModel)
    {M N : (nonnegative A).FullSubcategory} (f : M ⟶ N)
    (h : ∀ (n : ℕ) (z : (𝟙_ SSet.{v}) _⦋n⦌),
      ((S.iso M N).hom.app (op ⦋n⦌) ((eHomEquiv SSet.{v} f).app (op ⦋n⦌) z)).1 =
        SimplexFamily.unit n (ofHom f.hom)) :
    eHomEquiv SSet.{v} f ≫ (enrichedFunctor S).map M N =
      eHomEquiv SSet.{v} ((nonnegativeΓ₀ A).map f) := by
  refine mappingSpace_hom_ext fun m z => ?_
  refine (enrichedMap_app_id
    ((S.iso M N).hom.app (op ⦋m⦌) ((eHomEquiv SSet.{v} f).app _ z))).trans ?_
  rw [h]
  refine (SimplexFamily.unit_prod_apply (objectMapsPairing _ M.obj N.obj) (ofHom f.hom)
    (projectionFamily M m) m (𝟙 _)).trans ?_
  have hr := HomologicalComplex.congr_hom (Normalization.map_gamma_r ((restrictNat A).map f)) m
  refine Eq.trans ?_ hr.symm
  refine congrArg₂ (· ≫ ·) ((congrArg (· ≫ projection M m)
    (((nonnegativeΓ₀ A).obj M).map_id _)).trans (Category.id_comp _)) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (f.hom.f m ≫ ·) ?_).trans (Category.comp_id _))
  exact (N.obj.XIsoOfEq_hom_comp_XIsoOfEq_hom _ _).trans (by simp)

end HigherAlgebra.DoldKan
