module

public import HigherAlgebra.MarkedSimplicialSet.ConstantObject
public import HigherAlgebra.MarkedSimplicialSet.MappingSpaceInclusion
public import HigherToposTheory.Chapter3.MarkedSharpEnrichment

/-!
# Mapping spaces from a constant object

Let `T` be a set of edges of `S`, and let `s` be a vertex of `S` whose degenerate edge is in `T`.
The mapping space from the constant object of a marked simplicial set `X` to an object `Y` of
`MarkedOver T` is isomorphic to the mapping space from `X` to the fiber of `Y` over `s`
(`MarkedOver.exists_const_hom_iso`). The isomorphism is natural in `X`
(`MarkedOver.const_hom_iso_naturality`).

Both mapping spaces are contained in the simplicial set of all maps from `X` to `Y`, and they have
the same simplices there.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.SimplicialCategory MonoidalCategory
open MonoidalClosed
open HigherToposTheory (MarkedSSet)
open HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)} {s : S _⦋0⦌} (hs : SSet.const s ∈ T)

/-- A map `h : X × K ⟶ Y` comes from a map from `K` to the mapping space if and only if it sends the
pairs of a marked edge and an arbitrary edge to marked edges. -/
private theorem exists_uncurry_comp_sharpMapIncl_iff {K : SSet.{u}} {X Y : MarkedSSet.{u}}
    (h : X.obj ⊗ K ⟶ Y.obj) :
    (∃ g : K ⟶ (MarkedSSet.sharpMap X Y : SSet.{u}), uncurry (g ≫ sharpMapIncl X Y) = h) ↔
      ∀ a ∈ X.marked, ∀ f : (Δ[1] : SSet.{u}) ⟶ K, lift a f ≫ h ∈ Y.marked := by
  constructor
  · rintro ⟨g, rfl⟩ a ha f
    exact (sharpMapHomEquiv X Y K g).map_mem (e := lift a f)
      ⟨(congrArg (· ∈ X.marked) (lift_fst a f)).mpr ha, trivial⟩
  · intro hm
    let φ : X ⊗ sharp.obj K ⟶ Y := ⟨h, fun {b} hb ↦ by
      rw [← lift_comp_fst_snd b]
      exact hm _ hb.1 _⟩
    exact ⟨(sharpMapHomEquiv X Y K).symm φ, (congrArg uncurry
      (sharpMapHomEquiv_symm_incl X Y K φ)).trans (uncurry_curry h)⟩

/-- Restriction along `α : X ⟶ X'` is composition with the map of simplicial sets. -/
private theorem markedCoreMap_pre_comp_sharpMapIncl {X X' : MarkedSSet.{u}} (α : X ⟶ X')
    (Y : MarkedSSet.{u}) : markedCoreMap ((pre α).app Y) ≫ sharpMapIncl X Y =
      sharpMapIncl X' Y ≫ (pre α.hom).app Y.obj := by
  have h : ((pre α).app Y).hom ≫ (ihomSubcomplex X Y).ι =
      (ihomSubcomplex X' Y).ι ≫ (pre α.hom).app Y.obj := by
    apply uncurry_injective
    refine (congrArg MarkedSSet.Hom.hom (uncurry_pre α Y)).trans (Eq.symm ?_)
    refine (uncurry_natural_left _ _).trans ((congrArg _ (uncurry_pre _ _)).trans ?_)
    exact whisker_exchange_assoc _ _ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ihomSubcomplex X Y).ι)
    (markedCoreMap_ι ((pre α).app Y))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)

/-- The inclusion of the maps from `X` to the fiber of `Y` into the maps from `X` to `Y`. -/
private noncomputable abbrev fiberInclusion (s : S _⦋0⦌) (X : MarkedSSet.{u}) (Y : MarkedOver T) :
    (MarkedSSet.sharpMap X (fiberObj s Y) : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj.left.obj :=
  sharpMapIncl X (fiberObj s Y) ≫ (ihom X.obj).map (fiberι s Y)

private instance (X : MarkedSSet.{u}) (Y : MarkedOver T) : Mono (fiberInclusion s X Y) :=
  mono_comp _ _

/-- The mapping space from the constant object of `X` to `Y` is isomorphic to the mapping space from
`X` to the fiber of `Y`. The isomorphism is compatible with the inclusions into the simplicial set
of all maps from `X` to `Y`. -/
theorem exists_const_hom_iso (X : MarkedSSet.{u}) (Y : MarkedOver T) :
    ∃ i : ((const hs).obj X ⟶[SSet.{u}] Y) ≅ (MarkedSSet.sharpMap X (fiberObj s Y) : SSet.{u}),
      i.hom ≫ sharpMapIncl X (fiberObj s Y) ≫ (ihom X.obj).map (fiberι s Y) =
        homInclusion ((const hs).obj X) Y := by
  -- the given maps from the mapping spaces, as maps from products
  let P := (const hs).obj X
  obtain ⟨hw, hm⟩ := (exists_uncurry_comp_homInclusion_iff
    (uncurry (homInclusion P Y))).1 ⟨𝟙 _, congrArg uncurry (Category.id_comp _)⟩
  have hw' : uncurry (homInclusion P Y) ≫ Y.obj.hom.hom = SSet.const s :=
    hw.trans (SSet.comp_const _ _)
  have hm' := (exists_uncurry_comp_sharpMapIncl_iff
    (uncurry (sharpMapIncl X (fiberObj s Y)))).1 ⟨𝟙 _, congrArg uncurry (Category.id_comp _)⟩
  obtain ⟨a, ha⟩ := (exists_uncurry_comp_sharpMapIncl_iff (X := X)
    (fiberLift Y (uncurry (homInclusion P Y)) hw')).2 fun a ha f ↦ by
      change (lift a f ≫ fiberLift Y _ hw') ≫ fiberι s Y ∈ Y.obj.left.marked
      rw [Category.assoc, fiberLift_comp_fiberι]
      exact hm a ha f
  obtain ⟨b, hb⟩ := (exists_uncurry_comp_homInclusion_iff (X := P) (Y := Y)
    (uncurry (sharpMapIncl X (fiberObj s Y)) ≫ fiberι s Y)).2 ⟨by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fiberι_comp s Y)).trans ?_)
      exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm, fun a ha f ↦ by
      rw [← Category.assoc]
      exact hm' a ha f⟩
  have h₁ : a ≫ fiberInclusion s X Y = homInclusion P Y := by
    apply uncurry_injective
    rw [← Category.assoc, uncurry_natural_right, ha, fiberLift_comp_fiberι]
  have h₂ : b ≫ homInclusion P Y = fiberInclusion s X Y := by
    apply uncurry_injective
    rw [hb]
    exact (uncurry_natural_right _ _).symm
  refine ⟨⟨a, b, ?_, ?_⟩, h₁⟩
  · rw [← cancel_mono (homInclusion P Y), Category.assoc, h₂, h₁, Category.id_comp]
  · rw [← cancel_mono (fiberInclusion s X Y), Category.assoc, h₁, h₂, Category.id_comp]

/-- The isomorphism of `exists_const_hom_iso` is natural in the marked simplicial set. -/
theorem const_hom_iso_naturality {X X' : MarkedSSet.{u}} (α : X ⟶ X') (Y : MarkedOver T)
    {i : ((const hs).obj X ⟶[SSet.{u}] Y) ≅ (MarkedSSet.sharpMap X (fiberObj s Y) : SSet.{u})}
    {i' : ((const hs).obj X' ⟶[SSet.{u}] Y) ≅ (MarkedSSet.sharpMap X' (fiberObj s Y) : SSet.{u})}
    (hi : i.hom ≫ sharpMapIncl X (fiberObj s Y) ≫ (ihom X.obj).map (fiberι s Y) =
      homInclusion ((const hs).obj X) Y)
    (hi' : i'.hom ≫ sharpMapIncl X' (fiberObj s Y) ≫ (ihom X'.obj).map (fiberι s Y) =
      homInclusion ((const hs).obj X') Y) :
    i'.hom ≫ markedCoreMap ((pre α).app (fiberObj s Y)) = precomp ((const hs).map α) Y ≫ i.hom := by
  refine (cancel_mono (fiberInclusion s X Y)).1 ?_
  have h := (pre α.hom).naturality (fiberι s Y)
  refine Eq.trans ?_ ((precomp_comp_homInclusion ((const hs).map α) Y).symm.trans
    ((congrArg (precomp ((const hs).map α) Y ≫ ·) hi.symm).trans (Category.assoc _ _ _).symm))
  refine Eq.trans ?_ (congrArg (· ≫ (pre α.hom).app Y.obj.left.obj) hi')
  refine (Category.assoc _ _ _).trans ((congrArg (i'.hom ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ihom X.obj).map (fiberι s Y))
    (markedCoreMap_pre_comp_sharpMapIncl α (fiberObj s Y))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.symm).trans (Category.assoc _ _ _).symm)

/-- Let `N` be isomorphic to the fiber of `Y` over `s`. Restriction along the constant object of
`α : X ⟶ X'` for mapping spaces into `Y` is isomorphic to restriction along `α` for mapping spaces
into `N`. -/
theorem nonempty_precomp_const_map_iso {X X' : MarkedSSet.{u}} (α : X ⟶ X') {Y : MarkedOver T}
    {N : MarkedSSet.{u}} (e : fiberObj s Y ≅ N) :
    Nonempty (Arrow.mk (precomp ((const hs).map α) Y) ≅
      Arrow.mk (markedCoreMap ((pre α).app N))) := by
  obtain ⟨i, hi⟩ := exists_const_hom_iso hs X Y
  obtain ⟨i', hi'⟩ := exists_const_hom_iso hs X' Y
  let j (A : MarkedSSet.{u}) := markedCoreFunctor.mapIso ((ihom A).mapIso e)
  have h : (j X').hom ≫ markedCoreMap ((pre α).app N) =
      markedCoreMap ((pre α).app (fiberObj s Y)) ≫ (j X).hom :=
    (markedCoreFunctor.map_comp _ _).symm.trans
      ((congrArg markedCoreFunctor.map ((pre α).naturality e.hom)).trans
        (markedCoreFunctor.map_comp _ _))
  refine ⟨Arrow.isoMk (i' ≪≫ j X') (i ≪≫ j X) ((Category.assoc _ _ _).trans ?_)⟩
  refine (congrArg (i'.hom ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ (j X).hom) (const_hom_iso_naturality hs α _ hi hi')).trans
    (Category.assoc _ _ _)

end HigherAlgebra.MarkedOver
