module

public import HigherAlgebra.MarkedSimplicialSet.CorrespondenceTranspose
public import HigherAlgebra.Quasicategory.RelativeMapsCylinder
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import HigherAlgebra.Quasicategory.ProductFiberSquares
import LeanFormalizations.Quasicategories.CoherentMappingSpaceTransport
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Mapping spaces of the right adjoint of a correspondence

Let `E` be the value at `O` of the right adjoint of a correspondence `C ⟵ K ⟶ C'`. Let `φ` be an
edge of `C` and let `V` be the base change of `K` along `φ`. Let `x` and `y` be vertices of `E` over
the source and the target of `φ`. They are given by maps from the fibers of `V` over the two
vertices of `Δ[1]` to `O`. We show that the space of edges from `x` to `y` over `φ` is the
simplicial set of maps from `V` to `O` over `C'` that restrict to the given maps on the two fibers.
We use this to compare the mapping spaces of the right adjoints of two correspondences.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherAlgebra.MarkedOver HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherAlgebra.Quasicategory
open HigherToposTheory (MarkedSSet)
open LeanFormalizations.Quasicategories (cylinderMappingFiber cylinderMappingFiberHomEquiv
  cylinderMappingFiberHomEquiv_naturality cylinderMappingFiberMap leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver

variable {C C' K L : MarkedSSet.{u}} {π : K ⟶ C} {π' : K ⟶ C'} {ρ : L ⟶ C} {ρ' : L ⟶ C'}
  {O : MarkedOver C'.marked}

/-- A map from a cylinder to `Δ[1]` that is constant with value `0` at the left end and constant
with value `1` at the right end is the projection. -/
private theorem cylinder_hom_ext {K : SSet.{u}} {a : (Δ[1] : SSet.{u}) ⊗ K ⟶ Δ[1]}
    (h₀ : leftCylinderEndpoint 0 K ≫ a = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (h₁ : leftCylinderEndpoint 1 K ≫ a = SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
    a = fst _ _ := by
  refine LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices fun ⟨t, k⟩ ↦ ?_
  obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases t
  · exact congrArg (fun F : K ⟶ Δ[1] ↦ F.app (op ⦋0⦌) k) h₀
  · exact congrArg (fun F : K ⟶ Δ[1] ↦ F.app (op ⦋0⦌) k) h₁

private theorem isPullback_whiskerRight {W T X Y : SSet.{u}} {a : T ⟶ W} {b : T ⟶ X} {ω : W ⟶ Y}
    {p : X ⟶ Y} (sq : IsPullback a b ω p) (S : SSet.{u}) :
    IsPullback (a ▷ S) (fst T S ≫ b) (fst W S ≫ ω) p :=
  IsPullback.paste_vert ((isPullback_snd_whiskerLeft S a).flip.of_iso (β_ S T) (β_ S W) (.refl _)
    (.refl _) (by simp) (by simp) (by simp) (by simp)) sq

variable {φ : (Δ[1] : SSet.{u}) ⟶ C.obj} {V F Z : SSet.{u}} {a : V ⟶ Δ[1]} {b : V ⟶ K.obj}
  {i₀ : F ⟶ V} {i₁ : Z ⟶ V}

section Value

variable {c : C.obj _⦋0⦌} {F : SSet.{u}} {b : F ⟶ K.obj}

/-- The map from a fiber of `K` to `O` that is given by a vertex of the right adjoint. -/
noncomputable def fiberValue
    (sq : IsPullback (stdSimplex.isTerminalObj₀.from F) b (SSet.const c) π.hom)
    (x : ((correspondenceRightFunctor π π').obj O).obj.left.obj _⦋0⦌)
    (hx : ((correspondenceRightFunctor π π').obj O).obj.hom.hom.app (op ⦋0⦌) x = c) :
    F ⟶ O.obj.left.obj :=
  (correspondenceTranspose (π' := π') sq ⟨SSet.const x, by rw [SSet.const_comp, hx]⟩).1

private theorem isPullback_snd
    (sq : IsPullback (stdSimplex.isTerminalObj₀.from F) b (SSet.const c) π.hom) (S : SSet.{u}) :
    IsPullback (snd F S) (fst F S ≫ b) (SSet.const c) π.hom := by
  refine (isPullback_whiskerRight sq S).of_iso (.refl _)
    { hom := snd _ _
      inv := lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S)
      hom_inv_id := CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by simp)
      inv_hom_id := by simp } (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp [SSet.comp_const]
  · simp

private theorem transpose_const
    (sq : IsPullback (stdSimplex.isTerminalObj₀.from F) b (SSet.const c) π.hom)
    (x : ((correspondenceRightFunctor π π').obj O).obj.left.obj _⦋0⦌)
    (hx : ((correspondenceRightFunctor π π').obj O).obj.hom.hom.app (op ⦋0⦌) x = c) (S : SSet.{u})
    (sq' : IsPullback (snd F S) (fst F S ≫ b) (SSet.const c) π.hom)
    (k : { k : S ⟶ ((correspondenceRightFunctor π π').obj O).obj.left.obj //
      k ≫ ((correspondenceRightFunctor π π').obj O).obj.hom.hom = SSet.const c })
    (hk : k.1 = SSet.const x) :
    (correspondenceTranspose sq' k).1 = fst F S ≫ fiberValue (π' := π') sq x hx := by
  refine correspondenceTranspose_comp sq sq' (w := stdSimplex.isTerminalObj₀.from S)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl _ _ ?_
  rw [hk]
  exact SSet.comp_const _ _

end Value

/-- The fiber of `V` over a vertex of `Δ[1]` is a fiber of `K`. -/
theorem isPullback_edgeFiber (sq : IsPullback a b φ π.hom) {v : Fin 2}
    (sq₀ : IsPullback i₀ (stdSimplex.isTerminalObj₀.from F) a
      (SSet.const (stdSimplex.obj₀Equiv.symm v))) :
    IsPullback (stdSimplex.isTerminalObj₀.from F) (i₀ ≫ b)
      (SSet.const (φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm v))) π.hom := by
  have h := (sq₀.paste_horiz sq.flip).flip
  rwa [SSet.const_comp] at h

/-- The value of a map over an edge at one of the end points, in terms of its transpose. -/
private theorem endpoint_comp_eq_const_iff (sq : IsPullback a b φ π.hom) {v : Fin 2}
    (sq₀ : IsPullback i₀ (stdSimplex.isTerminalObj₀.from F) a
      (SSet.const (stdSimplex.obj₀Equiv.symm v))) {x₀}
    (hx : ((correspondenceRightFunctor π π').obj O).obj.hom.hom.app (op ⦋0⦌) x₀ =
      φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm v)) {S : SSet.{u}}
    (k : { k : Δ[1] ⊗ S ⟶ ((correspondenceRightFunctor π π').obj O).obj.left.obj //
      k ≫ ((correspondenceRightFunctor π π').obj O).obj.hom.hom = fst _ _ ≫ φ }) :
    leftCylinderEndpoint v S ≫ k.1 = SSet.const x₀ ↔
      i₀ ▷ S ≫ (correspondenceTranspose (π' := π') (isPullback_whiskerRight sq S) k).1 =
        fst F S ≫ fiberValue (π' := π') (isPullback_edgeFiber sq sq₀) x₀ hx := by
  have sq' := isPullback_snd (isPullback_edgeFiber sq sq₀) S
  have hl : leftCylinderEndpoint v S ≫ fst _ _ = SSet.const (stdSimplex.obj₀Equiv.symm v) :=
    lift_fst _ _
  have h₁ : i₀ ▷ S ≫ a ▷ S = snd F S ≫ leftCylinderEndpoint v S := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, hl, whiskerRight_fst, whiskerRight_fst_assoc, sq₀.w,
        SSet.comp_const, SSet.comp_const, SSet.comp_const]
    · rw [Category.assoc, Category.assoc, leftCylinderEndpoint, lift_snd, whiskerRight_snd,
        whiskerRight_snd, Category.comp_id]
  let k₀ : { k : S ⟶ ((correspondenceRightFunctor π π').obj O).obj.left.obj //
      k ≫ ((correspondenceRightFunctor π π').obj O).obj.hom.hom = SSet.const _ } :=
    ⟨leftCylinderEndpoint v S ≫ k.1, by rw [Category.assoc, k.2, reassoc_of% hl, SSet.const_comp]⟩
  let k₁ : { k : S ⟶ ((correspondenceRightFunctor π π').obj O).obj.left.obj //
      k ≫ ((correspondenceRightFunctor π π').obj O).obj.hom.hom = SSet.const _ } :=
    ⟨SSet.const x₀, by rw [SSet.const_comp, hx]⟩
  have e₀ : (correspondenceTranspose (π' := π') sq' k₀).1 = _ :=
    correspondenceTranspose_comp (isPullback_whiskerRight sq S) sq' h₁
      (by rw [whiskerRight_fst_assoc]) k k₀ rfl
  rw [← e₀, ← transpose_const (isPullback_edgeFiber sq sq₀) x₀ hx S sq' k₁ rfl, ← Subtype.ext_iff,
    (correspondenceTranspose sq').injective.eq_iff, Subtype.ext_iff]

/-- A family of maps with the given values over the vertices of `Δ[1]` preserves marked edges. -/
private theorem mem_marked_of_endpoint (sq : IsPullback a b φ π.hom) {v : Fin 2}
    (sq₀ : IsPullback i₀ (stdSimplex.isTerminalObj₀.from F) a
      (SSet.const (stdSimplex.obj₀Equiv.symm v))) {x₀}
    (hx : ((correspondenceRightFunctor π π').obj O).obj.hom.hom.app (op ⦋0⦌) x₀ =
      φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm v)) {S : SSet.{u}} {f : V ⊗ S ⟶ O.obj.left.obj}
    (hf : i₀ ▷ S ≫ f = fst F S ≫ fiberValue (π' := π') (isPullback_edgeFiber sq sq₀) x₀ hx)
    {e : (Δ[1] : SSet.{u}) ⟶ V ⊗ S} {s : S _⦋0⦌}
    (h₁ : e ≫ fst _ _ ≫ a = SSet.const (stdSimplex.obj₀Equiv.symm v))
    (h₂ : e ≫ snd _ _ = SSet.const s) (h₃ : e ≫ fst _ _ ≫ b ∈ K.marked) :
    e ≫ f ∈ O.obj.left.marked := by
  let e' : Δ[1] ⟶ F := sq₀.lift (e ≫ fst _ _) (stdSimplex.isTerminalObj₀.from _)
    (by rw [Category.assoc, h₁, SSet.comp_const])
  have he' : e' ≫ i₀ = e ≫ fst _ _ := sq₀.lift_fst _ _ _
  have he : e = lift e' (SSet.const s) ≫ i₀ ▷ S := by
    rw [lift_whiskerRight, he', ← h₂]
    exact CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _).symm (lift_snd _ _).symm
  rw [he, Category.assoc, hf, lift_fst_assoc]
  refine (correspondenceTranspose (π' := π') (isPullback_edgeFiber sq sq₀) _).2.map_mem e'
    (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rwa [reassoc_of% he']

section Edge

variable (sq : IsPullback a b φ π.hom)
  {x y : (pullback ((correspondenceRightFunctor π π').obj O).obj.hom.hom φ) _⦋0⦌}
  (hx : (pullback.snd _ φ).app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 0)
  (hy : (pullback.snd _ φ).app (op ⦋0⦌) y = stdSimplex.obj₀Equiv.symm 1)

include hx hy in
private theorem snd_eq {S : SSet.{u}} (χ : S ⟶ cylinderMappingFiber x y) :
    (cylinderMappingFiberHomEquiv x y χ).val ≫ pullback.snd _ φ = fst _ _ := by
  obtain ⟨h₀, h₁⟩ := (cylinderMappingFiberHomEquiv x y χ).property
  exact cylinder_hom_ext (by rw [reassoc_of% h₀, SSet.const_comp, hx])
    (by rw [reassoc_of% h₁, SSet.const_comp, hy])

/-- The universal family of maps that describes the mapping space of the right adjoint over an
edge. -/
noncomputable def mappingFiberFamily : V ⊗ cylinderMappingFiber x y ⟶ O.obj.left.obj :=
  (correspondenceTranspose (π' := π') (isPullback_whiskerRight sq _)
    ⟨(cylinderMappingFiberHomEquiv x y (𝟙 _)).val ≫ pullback.fst _ _, by
      rw [Category.assoc, pullback.condition, ← Category.assoc, snd_eq hx hy]⟩).1

private theorem family_comp {S : SSet.{u}} (χ : S ⟶ cylinderMappingFiber x y)
    (k : { k : Δ[1] ⊗ S ⟶ ((correspondenceRightFunctor π π').obj O).obj.left.obj //
      k ≫ ((correspondenceRightFunctor π π').obj O).obj.hom.hom = fst _ _ ≫ φ })
    (hk : k.1 = (cylinderMappingFiberHomEquiv x y χ).val ≫ pullback.fst _ _) :
    (correspondenceTranspose (isPullback_whiskerRight sq S) k).1 =
      V ◁ χ ≫ mappingFiberFamily (π' := π') sq hx hy := by
  have h₁ : V ◁ χ ≫ a ▷ _ = a ▷ S ≫ Δ[1] ◁ χ := whisker_exchange a χ
  have h₂ : V ◁ χ ≫ fst V _ ≫ b = fst V S ≫ b := by rw [whiskerLeft_fst_assoc]
  have h₃ : Δ[1] ◁ χ ≫ (cylinderMappingFiberHomEquiv x y (𝟙 _)).val ≫ pullback.fst _ φ = k.1 := by
    rw [hk, ← Category.assoc, ← cylinderMappingFiberHomEquiv_naturality, Category.comp_id]
  exact correspondenceTranspose_comp (isPullback_whiskerRight sq _) (isPullback_whiskerRight sq S)
    h₁ h₂ _ k h₃

/-- The space of edges from `x` to `y` over `φ` is the simplicial set of maps from `V` to `O` over
`C'` with the values over the two vertices that are given by `x` and `y`. -/
theorem isRelativeMaps_mappingFiberFamily
    (sq₀ : IsPullback i₀ (stdSimplex.isTerminalObj₀.from F) a
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
    (sq₁ : IsPullback i₁ (stdSimplex.isTerminalObj₀.from Z) a
      (SSet.const (stdSimplex.obj₀Equiv.symm 1))) {x₀ y₀}
    (hx₀ : (pullback.fst _ φ).app (op ⦋0⦌) x = x₀) (hy₀ : (pullback.fst _ φ).app (op ⦋0⦌) y = y₀)
    (hx' : ((correspondenceRightFunctor π π').obj O).obj.hom.hom.app (op ⦋0⦌) x₀ =
      φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    (hy' : ((correspondenceRightFunctor π π').obj O).obj.hom.hom.app (op ⦋0⦌) y₀ =
      φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :
    IsRelativeMaps i₀ i₁ (b ≫ π'.hom) O.obj.hom.hom
      (fiberValue (π' := π') (isPullback_edgeFiber sq sq₀) x₀ hx')
      (fiberValue (π' := π') (isPullback_edgeFiber sq sq₁) y₀ hy')
      (mappingFiberFamily (π' := π') sq hx hy) := by
  have hE {S : SSet.{u}} (χ : S ⟶ cylinderMappingFiber x y) :
      ((cylinderMappingFiberHomEquiv x y χ).val ≫ pullback.fst _ _) ≫
        ((correspondenceRightFunctor π π').obj O).obj.hom.hom = fst _ _ ≫ φ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, snd_eq hx hy]
  have hends {S : SSet.{u}} (χ : S ⟶ cylinderMappingFiber x y) :
      leftCylinderEndpoint 0 S ≫ (cylinderMappingFiberHomEquiv x y χ).val ≫ pullback.fst _ _ =
        SSet.const x₀ ∧
      leftCylinderEndpoint 1 S ≫ (cylinderMappingFiberHomEquiv x y χ).val ≫ pullback.fst _ _ =
        SSet.const y₀ := by
    obtain ⟨h₀, h₁⟩ := (cylinderMappingFiberHomEquiv x y χ).property
    exact ⟨by rw [reassoc_of% h₀, SSet.const_comp, hx₀],
      by rw [reassoc_of% h₁, SSet.const_comp, hy₀]⟩
  have hu := (correspondenceTranspose (π' := π') (isPullback_whiskerRight sq _) ⟨_, hE (𝟙 _)⟩).2
  refine ⟨hu.over.trans (Category.assoc _ _ _),
    (endpoint_comp_eq_const_iff sq sq₀ hx' ⟨_, hE (𝟙 _)⟩).1 (hends _).1,
    (endpoint_comp_eq_const_iff sq sq₁ hy' ⟨_, hE (𝟙 _)⟩).1 (hends _).2, fun {S} f h h₀ h₁ ↦ ?_⟩
  have hf : IsTranspose π' O (a ▷ S) (fst V S ≫ b) f := by
    refine ⟨h.trans (Category.assoc _ _ _).symm, fun e ⟨w₁, w₂⟩ hw h₃ ↦ ?_⟩
    obtain ⟨v, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w₁
    have hw₁ : e ≫ fst _ _ ≫ a = SSet.const (stdSimplex.obj₀Equiv.symm v) := by
      have := hw =≫ fst _ _
      rw [Category.assoc, whiskerRight_fst] at this
      exact this.trans (SSet.const_comp _ _)
    have hw₂ : e ≫ snd _ _ = SSet.const w₂ := by
      have := hw =≫ snd _ _
      rw [Category.assoc, whiskerRight_snd] at this
      exact this.trans (SSet.const_comp _ _)
    obtain rfl | rfl := Fin.exists_fin_two.1 ⟨v, rfl⟩
    · exact mem_marked_of_endpoint sq sq₀ hx' h₀ hw₁ hw₂ h₃
    · exact mem_marked_of_endpoint sq sq₁ hy' h₁ hw₁ hw₂ h₃
  obtain ⟨k, hk⟩ := (correspondenceTranspose (π := π) (isPullback_whiskerRight sq S)).surjective
    ⟨f, hf⟩
  have hk' : (correspondenceTranspose (π' := π') (isPullback_whiskerRight sq S) k).1 = f :=
    congrArg Subtype.val hk
  have key (χ : S ⟶ cylinderMappingFiber x y) : V ◁ χ ≫ mappingFiberFamily (π' := π') sq hx hy = f ↔
      (cylinderMappingFiberHomEquiv x y χ).val ≫ pullback.fst _ _ = k.1 := by
    rw [← family_comp sq hx hy χ ⟨_, hE χ⟩ rfl, ← hk', ← Subtype.ext_iff,
      (correspondenceTranspose (isPullback_whiskerRight sq S)).injective.eq_iff, Subtype.ext_iff]
  have hl {v : Fin 2} {z : (pullback ((correspondenceRightFunctor π π').obj O).obj.hom.hom φ) _⦋0⦌}
      {z₀} (hz : (pullback.fst _ φ).app (op ⦋0⦌) z = z₀)
      (hz' : (pullback.snd _ φ).app (op ⦋0⦌) z = stdSimplex.obj₀Equiv.symm v)
      (h : leftCylinderEndpoint v S ≫ k.1 = SSet.const z₀) :
      leftCylinderEndpoint v S ≫ pullback.lift k.1 (fst _ _) k.2 = SSet.const z := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, h, SSet.const_comp, hz]
    · rw [Category.assoc, pullback.lift_snd, SSet.const_comp, hz']
      exact lift_fst _ _
  refine ⟨(cylinderMappingFiberHomEquiv x y).symm ⟨pullback.lift k.1 (fst _ _) k.2,
    hl hx₀ hx ((endpoint_comp_eq_const_iff sq sq₀ hx' k).2 (hk'.symm ▸ h₀)),
    hl hy₀ hy ((endpoint_comp_eq_const_iff sq sq₁ hy' k).2 (hk'.symm ▸ h₁))⟩, (key _).2 ?_,
    fun χ hχ ↦ (cylinderMappingFiberHomEquiv x y).injective (Subtype.ext (pullback.hom_ext ?_ ?_))⟩
  · rw [Equiv.apply_symm_apply, pullback.lift_fst]
  · rw [Equiv.apply_symm_apply, pullback.lift_fst, (key χ).1 hχ]
  · rw [Equiv.apply_symm_apply, pullback.lift_snd, snd_eq hx hy]

end Edge

section Change

open HigherToposTheory (baseChangeMap)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpaceMap
  hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_cylinderMappingFiberMap
  cylinderMappingFiberMap_homEquiv cylinderMappingFiber_kanComplex)

variable {κ : K ⟶ L} (hκ : κ ≫ ρ = π) (hκ' : κ ≫ ρ' = π')

/-- The map of right adjoints that is induced by `κ` is a map over `C`. -/
theorem correspondenceRightMap_comp (O : MarkedOver C'.marked) :
    (correspondenceRightMap κ hκ hκ' O).hom.left.hom ≫
      ((correspondenceRightFunctor π π').obj O).obj.hom.hom =
        ((correspondenceRightFunctor ρ ρ').obj O).obj.hom.hom :=
  congrArg (fun k ↦ k.hom) (Over.w (correspondenceRightMap κ hκ hκ' O).hom)

private theorem fiberValue_rightMap {c : C.obj _⦋0⦌} {F F' : SSet.{u}} {b : F ⟶ L.obj}
    {b' : F' ⟶ K.obj} (sq : IsPullback (stdSimplex.isTerminalObj₀.from F) b (SSet.const c) ρ.hom)
    (sq' : IsPullback (stdSimplex.isTerminalObj₀.from F') b' (SSet.const c) π.hom) {x y}
    (hx : ((correspondenceRightFunctor ρ ρ').obj O).obj.hom.hom.app (op ⦋0⦌) x = c)
    (hy : ((correspondenceRightFunctor π π').obj O).obj.hom.hom.app (op ⦋0⦌) y = c)
    (hxy : (correspondenceRightMap κ hκ hκ' O).hom.left.hom.app (op ⦋0⦌) x = y) {g : F' ⟶ F}
    (hg : g ≫ b = b' ≫ κ.hom) :
    fiberValue (π' := π') sq' y hy = g ≫ fiberValue (π' := ρ') sq x hx :=
  correspondenceTranspose_comp_rightMap hκ hκ' sq' sq (stdSimplex.isTerminalObj₀.hom_ext _ _) hg
    _ _ (by rw [SSet.const_comp, hxy])

variable {φ : (Δ[1] : SSet.{u}) ⟶ C.obj} {V V' : SSet.{u}} {a : V ⟶ Δ[1]}
  {b : V ⟶ L.obj} {a' : V' ⟶ Δ[1]} {b' : V' ⟶ K.obj} (sq : IsPullback a b φ ρ.hom)
  (sq' : IsPullback a' b' φ π.hom) {c : V' ⟶ V} (hc : c ≫ a = a') (hc' : c ≫ b = b' ≫ κ.hom)
  {x y : (pullback ((correspondenceRightFunctor ρ ρ').obj O).obj.hom.hom φ) _⦋0⦌}
  (hx : (pullback.snd _ φ).app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 0)
  (hy : (pullback.snd _ φ).app (op ⦋0⦌) y = stdSimplex.obj₀Equiv.symm 1)

private theorem app_pullback_fst {X S T : SSet.{u}} {p : X ⟶ S} {t : T ⟶ S}
    {z : (pullback p t) _⦋0⦌} {w : T _⦋0⦌} (hz : (pullback.snd p t).app (op ⦋0⦌) z = w) :
    p.app (op ⦋0⦌) ((pullback.fst p t).app (op ⦋0⦌) z) = t.app (op ⦋0⦌) w := by
  rw [← hz]
  exact ConcreteCategory.congr_hom (congr_app (pullback.condition (f := p) (g := t)) (op ⦋0⦌)) z

private theorem baseChange_snd
    {x : (pullback ((correspondenceRightFunctor ρ ρ').obj O).obj.hom.hom φ) _⦋0⦌} {v}
    (hx : (pullback.snd _ φ).app (op ⦋0⦌) x = v) :
    (pullback.snd _ φ).app (op ⦋0⦌)
      ((baseChangeMap (correspondenceRightMap_comp hκ hκ' O) φ).app (op ⦋0⦌) x) = v := by
  rw [← hx, ← HigherToposTheory.baseChangeMap_snd (correspondenceRightMap_comp hκ hκ' O) φ]
  rfl

include hc hc' in
/-- The universal families of two correspondences are compatible. -/
private theorem family_rightMap :
    c ▷ _ ≫ mappingFiberFamily (π' := ρ') sq hx hy =
      V' ◁ cylinderMappingFiberMap (baseChangeMap (correspondenceRightMap_comp hκ hκ' O) φ) x y ≫
        mappingFiberFamily (π' := π') sq' (baseChange_snd hκ hκ' hx)
          (baseChange_snd hκ hκ' hy) := by
  let G := baseChangeMap (correspondenceRightMap_comp hκ hκ' O) φ
  let k : { k : Δ[1] ⊗ cylinderMappingFiber x y ⟶
      ((correspondenceRightFunctor ρ ρ').obj O).obj.left.obj //
      k ≫ ((correspondenceRightFunctor ρ ρ').obj O).obj.hom.hom = fst _ _ ≫ φ } :=
    ⟨(cylinderMappingFiberHomEquiv x y (𝟙 _)).val ≫ pullback.fst _ _, by
      rw [Category.assoc, pullback.condition, ← Category.assoc, snd_eq hx hy]⟩
  let k' : { k : Δ[1] ⊗ cylinderMappingFiber x y ⟶
      ((correspondenceRightFunctor π π').obj O).obj.left.obj //
      k ≫ ((correspondenceRightFunctor π π').obj O).obj.hom.hom = fst _ _ ≫ φ } :=
    ⟨k.1 ≫ (correspondenceRightMap κ hκ hκ' O).hom.left.hom, by
      rw [Category.assoc, correspondenceRightMap_comp, k.2]⟩
  have h₁ := correspondenceTranspose_comp_rightMap hκ hκ' (isPullback_whiskerRight sq' _)
    (isPullback_whiskerRight sq _) (t := c ▷ cylinderMappingFiber x y)
    (by rw [← comp_whiskerRight, hc])
    (by rw [whiskerRight_fst_assoc, hc', Category.assoc]) k k' rfl
  refine h₁.symm.trans (family_comp sq' _ _ (cylinderMappingFiberMap G x y) k' ?_)
  have h₂ := cylinderMappingFiberMap_homEquiv G x y (𝟙 _)
  rw [Category.id_comp] at h₂
  rw [h₂, Category.assoc, HigherToposTheory.baseChangeMap_fst]
  exact Category.assoc _ _ _

include sq hx hy in
/-- Let `V` be the base change along `φ` of a correspondence `C ⟵ L ⟶ C'`, and suppose that `V` is a
Cartesian fibration over `Δ[1]`. Let `κ` be a map from a correspondence `C ⟵ K ⟶ C'` such that the
base change of `K` along `φ` is a product `Z × Δ[1]`, and such that the induced map
`Z × Δ[1] ⟶ V` is a family of Cartesian edges and an isomorphism over the target of `φ`. Then the
map of right adjoints that is induced by `κ` is an equivalence on the mapping spaces over `φ`. -/
theorem hasSimplicialHomotopyInverse_rightMap_of_cylinder [C'.obj.Quasicategory]
    [O.obj.left.obj.Quasicategory] (hO : quasicategoryIsofibrations O.obj.hom.hom)
    (hE : innerFibrations ((correspondenceRightFunctor ρ ρ').obj O).obj.hom.hom)
    (hE' : innerFibrations ((correspondenceRightFunctor π π').obj O).obj.hom.hom)
    (hV : HigherToposTheory.IsCartesianFibration a) {Z : SSet.{u}} {b' : Z ⊗ Δ[1] ⟶ K.obj}
    (sq' : IsPullback (snd Z Δ[1]) b' φ π.hom) {c : Z ⊗ Δ[1] ⟶ V} (hc : c ≫ a = snd _ _)
    (hc' : c ≫ b = b' ≫ κ.hom) (hcart : ∀ z : Z _⦋0⦌,
      HigherToposTheory.IsCartesianEdge a (lift (SSet.const z) (𝟙 _) ≫ c))
    (sq₁ : IsPullback (lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ c)
      (stdSimplex.isTerminalObj₀.from Z) a (SSet.const (stdSimplex.obj₀Equiv.symm 1))) :
    HasSimplicialHomotopyInverse
      (rightMappingSpaceMap (baseChangeMap (correspondenceRightMap_comp hκ hκ' O) φ) x y) := by
  have q₁ : InnerFibration (pullback.snd
      ((correspondenceRightFunctor ρ ρ').obj O).obj.hom.hom φ) :=
    ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hE⟩
  have q₂ : InnerFibration (pullback.snd
      ((correspondenceRightFunctor π π').obj O).obj.hom.hom φ) :=
    ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hE'⟩
  have : (Δ[1] : SSet.{u}).Quasicategory := HigherToposTheory.quasicategory_stdSimplex 1
  have := quasicategory_of_innerFibration (pullback.snd
    ((correspondenceRightFunctor ρ ρ').obj O).obj.hom.hom φ)
  have := quasicategory_of_innerFibration (pullback.snd
    ((correspondenceRightFunctor π π').obj O).obj.hom.hom φ)
  let G := baseChangeMap (correspondenceRightMap_comp hκ hκ' O) φ
  rw [hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_cylinderMappingFiberMap]
  have := cylinderMappingFiber_kanComplex x y
  have := cylinderMappingFiber_kanComplex
    (G.app (op ⦋0⦌) x) (G.app (op ⦋0⦌) y)
  rw [← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan]
  let d : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have sq₀ : IsPullback (pullback.fst a d) (stdSimplex.isTerminalObj₀.from _) a d := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (pullback.snd a d)]
    exact IsPullback.of_hasPullback _ _
  have hend (v : Fin 2) : lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm v)) ≫ snd Z Δ[1] =
      stdSimplex.isTerminalObj₀.from Z ≫ SSet.const (stdSimplex.obj₀Equiv.symm v) := by
    rw [lift_snd, SSet.comp_const]
  let g : Z ⟶ _ := sq₀.lift (lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ c)
    (stdSimplex.isTerminalObj₀.from Z) (by rw [Category.assoc, hc, hend])
  have hg : g ≫ pullback.fst a _ = lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ c :=
    sq₀.lift_fst _ _ _
  have sqZ (v : Fin 2) := isPullback_lift_const Z (stdSimplex.obj₀Equiv.symm v : Δ[1] _⦋0⦌)
  have hx' := app_pullback_fst hx
  have hy' := app_pullback_fst hy
  have hGx := app_pullback_fst (baseChange_snd hκ hκ' hx)
  have hGy := app_pullback_fst (baseChange_snd hκ hκ' hy)
  have hfst (z : (pullback ((correspondenceRightFunctor ρ ρ').obj O).obj.hom.hom φ) _⦋0⦌) :
      (correspondenceRightMap κ hκ hκ' O).hom.left.hom.app (op ⦋0⦌)
        ((pullback.fst _ φ).app (op ⦋0⦌) z) = (pullback.fst _ φ).app (op ⦋0⦌) (G.app (op ⦋0⦌) z) :=
    (ConcreteCategory.congr_hom (congr_app (HigherToposTheory.baseChangeMap_fst
      (correspondenceRightMap_comp hκ hκ' O) φ) (op ⦋0⦌)) z).symm
  have e₀ := fiberValue_rightMap hκ hκ' (isPullback_edgeFiber sq sq₀)
    (isPullback_edgeFiber sq' (sqZ 0)) hx' hGx (hfst x) (g := g)
    (by rw [reassoc_of% hg, hc', Category.assoc])
  have e₁ := fiberValue_rightMap hκ hκ' (isPullback_edgeFiber sq sq₁)
    (isPullback_edgeFiber sq' (sqZ 1)) hy' hGy (hfst y) (g := 𝟙 Z)
    (by rw [Category.id_comp, Category.assoc, hc', Category.assoc])
  rw [Category.id_comp] at e₁
  have H := isRelativeMaps_mappingFiberFamily sq hx hy sq₀ sq₁ rfl rfl hx' hy'
  have H' := isRelativeMaps_mappingFiberFamily sq' (baseChange_snd hκ hκ' hx)
    (baseChange_snd hκ hκ' hy) (sqZ 0) (sqZ 1) rfl rfl hGx hGy
  rw [e₀, e₁, show b' ≫ π'.hom = c ≫ b ≫ ρ'.hom by rw [reassoc_of% hc', ← hκ']; rfl] at H'
  exact H.categoricalEquivalences_cylinder hV hc hcart sq₀ sq₁ hg hO
    ((correspondenceTranspose _ _).2.over.trans (Category.assoc _ _ _))
    ((correspondenceTranspose _ _).2.over.trans (Category.assoc _ _ _)) H'
    (family_rightMap hκ hκ' sq sq' hc hc' hx hy)

end Change

end HigherAlgebra.MarkedOver
