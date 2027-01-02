module

public import HigherAlgebra.MarkedSimplicialSet.CorrespondencePrecomposition
import HigherAlgebra.MarkedSimplicialSet.FlatObject

/-!
# Simplicial subsets of the right adjoint of a correspondence

Let `C ⟵ K ⟶ C'` be a correspondence of marked simplicial sets and let `E` be the value of its right
adjoint at an object `O` over `C'`. A map of simplicial sets `W ⟶ E` over a given map `W ⟶ C` is the
same as a map `W ×_C K ⟶ O` over `C'` that sends an edge to a marked edge if its image in `W` is
constant and its image in `K` is marked. We describe this bijection, which we call transposition,
and show that it is compatible with maps in `W` and with maps of correspondences.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open HigherAlgebra.MarkedOver HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherToposTheory (MarkedSSet MarkedSSetOver)
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver

variable {C C' K L : MarkedSSet.{u}} {π : K ⟶ C} {π' : K ⟶ C'} {ρ : L ⟶ C} {ρ' : L ⟶ C'}
  {O : MarkedOver C'.marked}

/-- The fiber product `T` of `W` and `K`, in which the edges with constant image in `W` and marked
image in `K` are marked. -/
private def pullbackOver (π' : K ⟶ C') {W T : SSet.{u}} (a : T ⟶ W) (b : T ⟶ K.obj) :
    MarkedOver C'.marked :=
  ⟨MarkedSSetOver.mk ⟨T, {e | e ≫ a ∈ (MarkedSSet.flat.obj W).marked ∧ e ≫ b ∈ K.marked}, fun x ↦
    ⟨⟨_, (SSet.const_comp x a).symm⟩, (congrArg (· ∈ K.marked) (SSet.const_comp x b)).mpr
      (K.const_mem _)⟩⟩ (b ≫ π'.hom), fun _ he ↦ π'.map_mem he.2⟩

private def fst' (π' : K ⟶ C') {W T : SSet.{u}} (ω : W ⟶ C.obj) (a : T ⟶ W) (b : T ⟶ K.obj) :
    (pullbackOver π' a b).obj.left ⟶ ((toOver C).obj (MarkedOver.flat C.const_mem ω)).left :=
  ⟨a, fun h ↦ h.1⟩

private def snd' (π' : K ⟶ C') {W T : SSet.{u}} (a : T ⟶ W) (b : T ⟶ K.obj) :
    (pullbackOver π' a b).obj.left ⟶ K :=
  ⟨b, fun h ↦ h.2⟩

private theorem isPullback' {W T : SSet.{u}} {ω : W ⟶ C.obj} {a : T ⟶ W} {b : T ⟶ K.obj}
    (sq : IsPullback a b ω π.hom) :
    IsPullback (fst' π' ω a b) (snd' π' a b)
      ((toOver C).obj (MarkedOver.flat C.const_mem ω)).hom π :=
  MarkedSSet.isPullback_of_marked_iff sq fun _ ↦ Iff.rfl

/-- The condition on a map `f` from a fiber product `T` of `W` and `K` to `O` that describes the
maps from `W` to the right adjoint. -/
structure IsTranspose (π' : K ⟶ C') (O : MarkedOver C'.marked) {W T : SSet.{u}} (a : T ⟶ W)
    (b : T ⟶ K.obj) (f : T ⟶ O.obj.left.obj) : Prop where
  /-- The map `f` is a map over `C'`. -/
  over : f ≫ O.obj.hom.hom = b ≫ π'.hom
  /-- The map `f` sends the edges with constant image in `W` and marked image in `K` to marked
  edges. -/
  map_mem (e : (Δ[1] : SSet.{u}) ⟶ T) (w : W _⦋0⦌) (h : e ≫ a = SSet.const w)
    (h' : e ≫ b ∈ K.marked) : e ≫ f ∈ O.obj.left.marked

private def overEquiv {W : SSet.{u}} (ω : W ⟶ C.obj) (E : MarkedOver C.marked) :
    { k : W ⟶ E.obj.left.obj // k ≫ E.obj.hom.hom = ω } ≃ (MarkedOver.flat C.const_mem ω ⟶ E) where
  toFun k := flatLift C.const_mem k.1 k.2
  invFun g := ⟨g.hom.left.hom, congrArg (fun k ↦ k.hom) (Over.w g.hom)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def transposeEquiv {W T : SSet.{u}} (a : T ⟶ W) (b : T ⟶ K.obj) :
    (pullbackOver π' a b ⟶ O) ≃ { f : T ⟶ O.obj.left.obj // IsTranspose π' O a b f } where
  toFun g := ⟨g.hom.left.hom, congrArg (fun k ↦ k.hom) (Over.w g.hom),
    fun _ w h₁ h₂ ↦ g.hom.left.map_mem ⟨⟨w, h₁.symm⟩, h₂⟩⟩
  invFun f := ObjectProperty.homMk (Over.homMk
    ⟨f.1, fun {e} h ↦ f.2.map_mem e h.1.choose h.1.choose_spec.symm h.2⟩
      (MarkedSSet.hom_ext f.2.over))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Maps from `W` to the right adjoint at `O` over a given map `ω` correspond to maps from the fiber
product `T` of `W` and `K` to `O`. -/
noncomputable def correspondenceTranspose {W T : SSet.{u}} {ω : W ⟶ C.obj} {a : T ⟶ W}
    {b : T ⟶ K.obj} (sq : IsPullback a b ω π.hom) :
    { k : W ⟶ ((correspondenceRightFunctor π π').obj O).obj.left.obj //
      k ≫ ((correspondenceRightFunctor π π').obj O).obj.hom.hom = ω } ≃
      { f : T ⟶ O.obj.left.obj // IsTranspose π' O a b f } :=
  (overEquiv ω _).trans ((correspondenceHomEquiv (isPullback' (π' := π') sq) rfl).trans
    (transposeEquiv a b))

private def pullbackOverMap {W T W' T' : SSet.{u}} {a : T ⟶ W} {b : T ⟶ K.obj} {a' : T' ⟶ W'}
    {b' : T' ⟶ L.obj} (t : T ⟶ T') (w : W ⟶ W') (h₁ : t ≫ a' = a ≫ w)
    (h : t ≫ b' ≫ ρ'.hom = b ≫ π'.hom)
    (h₂ : ∀ e : (Δ[1] : SSet.{u}) ⟶ T, e ≫ b ∈ K.marked → e ≫ t ≫ b' ∈ L.marked) :
    pullbackOver π' a b ⟶ pullbackOver ρ' a' b' :=
  ObjectProperty.homMk (Over.homMk
    ⟨t, fun {e} he ↦ ⟨he.1.elim fun x hx ↦ ⟨w.app _ x, (SSet.const_comp x w).symm.trans
      ((congrArg (· ≫ w) hx).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h₁.symm).trans (Category.assoc _ _ _).symm)))⟩,
      (congrArg (· ∈ L.marked) (Category.assoc _ _ _)).mpr (h₂ e he.2)⟩⟩ (MarkedSSet.hom_ext h))

/-- Transposition is natural in `W`. -/
theorem correspondenceTranspose_comp {W T W' T' : SSet.{u}} {ω : W ⟶ C.obj} {a : T ⟶ W}
    {b : T ⟶ K.obj} (sq : IsPullback a b ω π.hom) {ω' : W' ⟶ C.obj} {a' : T' ⟶ W'}
    {b' : T' ⟶ K.obj} (sq' : IsPullback a' b' ω' π.hom) {w : W' ⟶ W} {t : T' ⟶ T}
    (h₁ : t ≫ a = a' ≫ w) (h₂ : t ≫ b = b')
    (k : { k : W ⟶ ((correspondenceRightFunctor π π').obj O).obj.left.obj //
      k ≫ ((correspondenceRightFunctor π π').obj O).obj.hom.hom = ω })
    (k' : { k : W' ⟶ ((correspondenceRightFunctor π π').obj O).obj.left.obj //
      k ≫ ((correspondenceRightFunctor π π').obj O).obj.hom.hom = ω' }) (hk : w ≫ k.1 = k'.1) :
    (correspondenceTranspose sq' k').1 = t ≫ (correspondenceTranspose (π' := π') sq k).1 := by
  have hω : w ≫ ω = ω' := by rw [← k.2, ← k'.2, ← hk, Category.assoc]
  let m : pullbackOver π' a' b' ⟶ pullbackOver π' a b := pullbackOverMap t w h₁
    (by rw [reassoc_of% h₂]) fun e he ↦ by rwa [h₂]
  let g : MarkedOver.flat C.const_mem ω' ⟶ MarkedOver.flat C.const_mem ω :=
    flatLift C.const_mem (Y := MarkedOver.flat C.const_mem ω) w hω
  have h := correspondenceHomEquiv_comp (isPullback' (π' := π') sq') rfl
    (isPullback' (π' := π') sq) rfl g m (MarkedSSet.hom_ext h₁) (MarkedSSet.hom_ext h₂)
    (overEquiv ω _ k)
  have hg : g ≫ overEquiv ω _ k = overEquiv ω' _ k' := MarkedOver.hom_ext hk
  rw [hg] at h
  exact congrArg (fun f ↦ f.hom.left.hom) h

/-- Transposition is compatible with maps of correspondences. -/
theorem correspondenceTranspose_comp_rightMap {κ : K ⟶ L} (hκ : κ ≫ ρ = π) (hκ' : κ ≫ ρ' = π')
    {W T T' : SSet.{u}} {ω : W ⟶ C.obj} {a : T ⟶ W}
    {b : T ⟶ K.obj} (sq : IsPullback a b ω π.hom) {a' : T' ⟶ W}
    {b' : T' ⟶ L.obj} (sq' : IsPullback a' b' ω ρ.hom) {t : T ⟶ T'}
    (h₁ : t ≫ a' = a) (h₂ : t ≫ b' = b ≫ κ.hom)
    (k : { k : W ⟶ ((correspondenceRightFunctor ρ ρ').obj O).obj.left.obj //
      k ≫ ((correspondenceRightFunctor ρ ρ').obj O).obj.hom.hom = ω })
    (k' : { k : W ⟶ ((correspondenceRightFunctor π π').obj O).obj.left.obj //
      k ≫ ((correspondenceRightFunctor π π').obj O).obj.hom.hom = ω })
    (hk : k.1 ≫ (correspondenceRightMap κ hκ hκ' O).hom.left.hom = k'.1) :
    (correspondenceTranspose sq k').1 = t ≫ (correspondenceTranspose sq' k).1 := by
  let m : pullbackOver π' a b ⟶ pullbackOver ρ' a' b' := pullbackOverMap t (𝟙 W)
    (by rw [h₁, Category.comp_id]) (by rw [reassoc_of% h₂, ← hκ']; rfl) fun e he ↦ by
      rw [h₂, ← Category.assoc]
      exact κ.map_mem he
  have h := correspondenceHomEquiv_comp_rightMap hκ hκ' (isPullback' (π' := π') sq) rfl
    (isPullback' (π' := ρ') sq') rfl m (MarkedSSet.hom_ext h₁) (MarkedSSet.hom_ext h₂)
    (overEquiv ω _ k)
  have hg : overEquiv ω _ k ≫ correspondenceRightMap κ hκ hκ' O = overEquiv ω _ k' :=
    MarkedOver.hom_ext hk
  rw [hg] at h
  exact congrArg (fun f ↦ f.hom.left.hom) h

end HigherAlgebra.MarkedOver
