module

public import HigherAlgebra.DoldKan.QuasiInverse
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import HigherAlgebra.SimplicialCategory.SimplicialObjectTensor
import Mathlib.AlgebraicTopology.DoldKan.EquivalenceAdditive

/-!
# Maps into the Dold–Kan construction as normalized families

Let `A` be a preadditive category with finite coproducts, let `X` be a simplicial object of `A` and
let `L` be a chain complex in degrees `≥ 0`. A map from `X` to `Γ₀.obj L` is the same as a chain map
from the alternating face map complex of `X` to `L` that kills all degeneracies.

For a simplicial set `K` we describe the maps from `K` to the simplicial set of maps from `X` to
`Γ₀.obj L` in the same way. Such a map is given by a `MapFamily K X L`. This is a family of maps
`X _⦋m⦌ ⟶ L.X m`, one for each `m`-simplex of `K`, that kills degeneracies and is compatible with
the differentials. The correspondence is `mapFamilyEquiv`. For `K = Δ[n]` this describes the
`n`-simplices of the mapping space. The proof uses the tensor of `X` with `Δ[n]`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology AlgebraicTopology.DoldKan
open scoped Simplicial DoldKan

universe w v u

namespace HigherAlgebra.DoldKan

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- A normalized family of maps from a simplicial object `X` to a chain complex `L`, indexed by the
simplices of a simplicial set `K`. -/
@[ext]
structure MapFamily (K : SSet.{w}) (X : SimplicialObject A) (L : ChainComplex A ℕ) where
  /-- The map of a simplex. -/
  val (m : ℕ) (k : K _⦋m⦌) : X _⦋m⦌ ⟶ L.X m
  /-- The family kills degeneracies. -/
  σ_val (m : ℕ) (k : K _⦋m⦌) (j : Fin (m + 1)) : X.σ j ≫ val (m + 1) (K.σ j k) = 0
  /-- The differential of a value is the alternating sum over the faces. -/
  val_d (m : ℕ) (k : K _⦋m + 1⦌) : val (m + 1) k ≫ L.d (m + 1) m =
    ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • X.δ i ≫ val m (K.δ i k)

/-- The restriction of a family along a map of simplicial sets. -/
@[simps]
def MapFamily.map {K K' : SSet.{w}} {X : SimplicialObject A} {L : ChainComplex A ℕ} (f : K' ⟶ K)
    (t : MapFamily K X L) : MapFamily K' X L where
  val m k := t.val m (f.app _ k)
  σ_val m k j := by
    rw [show f.app _ (K'.σ j k) = K.σ j (f.app _ k) from f.naturality_apply _ k, t.σ_val]
  val_d m k := by
    rw [t.val_d]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show f.app _ (K'.δ i k) = K.δ i (f.app _ k) from f.naturality_apply _ k]

variable [HasFiniteCoproducts A] {X Y : SimplicialObject A} {L : ChainComplex A ℕ}

private theorem N₁_full_faithful :
    (N₁ : SimplicialObject A ⥤ _).Full ∧ (N₁ : SimplicialObject A ⥤ _).Faithful := by
  have : (N₂ : Idempotents.Karoubi (SimplicialObject A) ⥤ _).IsEquivalence :=
    inferInstanceAs (Preadditive.DoldKan.equivalence (C := A)).functor.IsEquivalence
  exact ⟨.of_iso toKaroubiCompN₂IsoN₁, .of_iso toKaroubiCompN₂IsoN₁⟩

/-- A map to `Γ₀.obj L` is determined by its composites with the projections to `L`. -/
theorem hom_Γ₀_ext {f g : Y ⟶ Γ₀.obj L}
    (h : ∀ n, f.app (op ⦋n⦌) ≫ (Normalization.gamma L).r.f n =
      g.app (op ⦋n⦌) ≫ (Normalization.gamma L).r.f n) : f = g := by
  have := N₁_full_faithful (A := A).2
  refine N₁.map_injective (Idempotents.Karoubi.hom_ext _ _
    (HomologicalComplex.hom_ext _ _ fun n => ?_))
  have h' := congrArg (· ≫ (Normalization.gamma L).i.f n) (h n)
  simp only [Category.assoc, Normalization.r_f_i_f] at h'
  exact (PInfty_f_naturality n f).symm.trans (h'.trans (PInfty_f_naturality n g))

/-- A chain map from the alternating face map complex to `L` that kills degeneracies comes from a
map to `Γ₀.obj L`. -/
theorem exists_hom_Γ₀ (v : K[Y] ⟶ L) (hv : ∀ n (i : Fin (n + 1)), Y.σ i ≫ v.f (n + 1) = 0) :
    ∃ f : Y ⟶ Γ₀.obj L, ∀ n, f.app (op ⦋n⦌) ≫ (Normalization.gamma L).r.f n = v.f n := by
  have := N₁_full_faithful (A := A).1
  have h₁ : PInfty ≫ v = v := HomologicalComplex.hom_ext _ _ fun n => by
    cases n with
    | zero => exact Category.id_comp _
    | succ n => exact (PInfty_f_comp_eq_self_iff _).2 (hv n)
  have h₂ : PInfty ≫ (v ≫ (Normalization.gamma L).i) ≫ PInfty = v ≫ (Normalization.gamma L).i := by
    rw [Category.assoc, Normalization.i_PInfty, reassoc_of% h₁]
  obtain ⟨f, hf⟩ := N₁.map_surjective (X := Y) (Y := Γ₀.obj L) ⟨v ≫ (Normalization.gamma L).i, h₂⟩
  refine ⟨f, fun n => ?_⟩
  have h₃ : PInfty ≫ AlternatingFaceMapComplex.map f = v ≫ (Normalization.gamma L).i :=
    congrArg Idempotents.Karoubi.Hom.f hf
  have h₄ := congrArg (fun t => t.f n ≫ (Normalization.gamma L).r.f n) h₃
  simp only [HomologicalComplex.comp_f, Category.assoc, Normalization.i_f_r_f] at h₄
  rw [Category.comp_id, AlternatingFaceMapComplex.map_f, ← PInfty_f_naturality_assoc,
    ← HomologicalComplex.comp_f, Normalization.PInfty_r] at h₄
  exact h₄

section

variable {K : SSet.{w}}

/-- The normalized family of a natural family of maps `X ⟶ Γ₀.obj L`. Its values are the
composites with the projections to `L`. -/
@[simps]
noncomputable def MapFamily.ofHomObj (φ : Functor.HomObj X (Γ₀.obj L) K) : MapFamily K X L where
  val m k := φ.app (op ⦋m⦌) k ≫ (Normalization.gamma L).r.f m
  σ_val m k j := by
    refine (reassoc_of% (φ.naturality (SimplexCategory.σ j).op k)) _ |>.trans ?_
    exact (congrArg (_ ≫ ·) ((Normalization.gamma L).σ_r_f m j)).trans comp_zero
  val_d m k := by
    rw [Category.assoc, (Normalization.gamma L).r.comm, AlternatingFaceMapComplex.obj_d_eq,
      Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    exact congrArg (_ • ·)
      ((reassoc_of% (φ.naturality (SimplexCategory.δ i).op k)) _).symm

/-- The family of a restriction is the restriction of the family. -/
theorem MapFamily.ofHomObj_map {K' : SSet.{w}} (f : K' ⟶ K) (φ : Functor.HomObj X (Γ₀.obj L) K) :
    ofHomObj (φ.map f) = (ofHomObj φ).map f :=
  rfl

private theorem ofHomObj_bijective_of_finite [∀ n, Finite (K _⦋n⦌)] : Function.Bijective
    (MapFamily.ofHomObj : Functor.HomObj X (Γ₀.obj L) K → MapFamily K X L) := by
  obtain ⟨T, ι, h⟩ := exists_isSimplicialTensor (K := K) X
  refine ⟨fun φ φ' e => (h.homObjEquiv _).injective (hom_Γ₀_ext fun n => h.hom_ext fun k => ?_),
    fun t => ?_⟩
  · rw [reassoc_of% h.ι_homObjEquiv, reassoc_of% h.ι_homObjEquiv]
    exact congrFun₂ (congrArg MapFamily.val e) n k
  · obtain ⟨g, hg⟩ := exists_hom_Γ₀ (Y := T) (L := L) (ChainComplex.ofHom
      (fun n => h.desc (t.val n)) fun n => by
        refine h.hom_ext fun k => ?_
        rw [h.ι_desc_assoc, t.val_d, AlternatingFaceMapComplex.obj_d_eq, Preadditive.sum_comp,
          Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
        refine congrArg (_ • ·) (Eq.symm ?_)
        refine (reassoc_of% (h.naturality _ _ (SimplexCategory.δ i) k).symm) _ |>.trans ?_
        exact congrArg (_ ≫ ·) (h.ι_desc _ _))
      fun n i => h.hom_ext fun k => by
        refine (reassoc_of% (h.naturality _ _ (SimplexCategory.σ i) k).symm) _ |>.trans ?_
        exact ((congrArg (_ ≫ ·) (h.ι_desc _ _)).trans (t.σ_val n k i)).trans comp_zero.symm
    refine ⟨(h.homObjEquiv _).symm g, MapFamily.ext (funext₂ fun n k => ?_)⟩
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hg n)).trans (h.ι_desc _ _))

end

variable {K : SSet.{v}}

/-- Every normalized family belongs to exactly one natural family of maps to `Γ₀.obj L`. -/
theorem MapFamily.ofHomObj_bijective : Function.Bijective
    (ofHomObj : Functor.HomObj X (Γ₀.obj L) K → MapFamily K X L) := by
  have hy {m : ℕ} (k : K _⦋m⦌) :
      (SSet.yonedaEquiv.symm k).app (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _)) = k :=
    SSet.yonedaEquiv.apply_symm_apply k
  refine ⟨fun φ φ' e => Functor.HomObj.ext (funext₂ fun Δ k => ?_), fun t => ?_⟩
  · obtain ⟨⟨m⟩⟩ := Δ
    have h : φ.map (SSet.yonedaEquiv.symm k) = φ'.map (SSet.yonedaEquiv.symm k) :=
      ofHomObj_bijective_of_finite.1 (congrArg (map (SSet.yonedaEquiv.symm k)) e)
    have h' := Functor.HomObj.congr_app h (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _))
    exact (congrArg (φ.app (op ⦋m⦌)) (hy k)).symm.trans
      (h'.trans (congrArg (φ'.app (op ⦋m⦌)) (hy k)))
  · choose φ hφ using fun (m : ℕ) (k : K _⦋m⦌) =>
      ofHomObj_bijective_of_finite.2 (t.map (SSet.yonedaEquiv.symm k))
    have hφ' {l m : ℕ} (α : ⦋l⦌ ⟶ ⦋m⦌) (k : K _⦋m⦌) :
        φ l (K.map α.op k) = (φ m k).map (SSet.stdSimplex.map α) := by
      refine ofHomObj_bijective_of_finite.1 ((hφ _ _).trans ?_)
      rw [ofHomObj_map, hφ]
      exact congrArg (fun f => t.map f) (SSet.yonedaEquiv_symm_naturality_left α k).symm
    refine ⟨{ app := fun Δ k => (φ Δ.unop.len k).app Δ (SSet.stdSimplex.objEquiv.symm (𝟙 _))
              naturality := ?_ }, MapFamily.ext (funext₂ fun m k => ?_)⟩
    · rintro ⟨⟨m⟩⟩ ⟨⟨l⟩⟩ ⟨α⟩ k
      refine Eq.trans ?_ ((φ m k).naturality α.op (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
      refine congrArg (X.map α.op ≫ ·) ((Functor.HomObj.congr_app (hφ' α k) _ _).trans ?_)
      refine congrArg ((φ m k).app (op ⦋l⦌)) (SSet.stdSimplex.objEquiv.injective ?_)
      exact (Category.id_comp α).trans (Category.comp_id α).symm
    · refine (congrFun₂ (congrArg MapFamily.val (hφ m k)) m _).trans ?_
      exact congrArg (t.val m) (hy k)

variable (K X L) in
/-- Maps from a simplicial set `K` to the simplicial set of maps from `X` to `Γ₀.obj L` correspond
to normalized families of maps from `X` to `L` indexed by the simplices of `K`. -/
noncomputable def mapFamilyEquiv : (K ⟶ (X ⟶[SSet.{v}] Γ₀.obj L)) ≃ MapFamily K X L :=
  (Functor.functorHomEquiv X (Γ₀.obj L) K).trans (Equiv.ofBijective _ MapFamily.ofHomObj_bijective)

/-- Maps to a mapping space are determined by the values at the identities, followed by the
projections to `L`. -/
theorem mappingSpace_hom_ext {f g : K ⟶ (X ⟶[SSet.{v}] Γ₀.obj L)}
    (h : ∀ (m : ℕ) (k : K _⦋m⦌),
      (f.app (op ⦋m⦌) k).app (op ⦋m⦌) (𝟙 _) ≫ (Normalization.gamma L).r.f m =
        (g.app (op ⦋m⦌) k).app (op ⦋m⦌) (𝟙 _) ≫ (Normalization.gamma L).r.f m) : f = g :=
  (mapFamilyEquiv X L K).injective (MapFamily.ext (funext₂ h))

/-- The correspondence is natural in the simplicial set. -/
theorem mapFamilyEquiv_comp {K' : SSet.{v}} (p : K' ⟶ K) (f : K ⟶ (X ⟶[SSet.{v}] Γ₀.obj L)) :
    mapFamilyEquiv X L K' (p ≫ f) = (mapFamilyEquiv X L K f).map p :=
  rfl

end HigherAlgebra.DoldKan
