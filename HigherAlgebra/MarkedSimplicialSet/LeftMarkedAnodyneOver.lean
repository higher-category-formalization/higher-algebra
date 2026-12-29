module

public import HigherAlgebra.MarkedSimplicialSet.LeftMarkedAnodyne
public import HigherAlgebra.MarkedSimplicialSet.Tensor
public import HigherToposTheory.Chapter3.MarkedAnodyne
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import HigherAlgebra.MarkedSimplicialSet.Cofibrations

/-!
# Left marked anodyne maps over a base with prescribed marked edges

Let `T` be a set of edges of `S` that contains the degenerate edges. A map in `MarkedOver T` is left
marked anodyne if its map of marked simplicial sets is left marked anodyne. The object
`MarkedOver.base hT`, which is `S` with the marked edges `T`, is terminal in `MarkedOver T`.

* `leftMarkedAnodyneOver_rlp_iff`: lifting for these maps is lifting for all left marked anodyne
  maps.
* `exists_generators_leftMarkedAnodyneOver`: a set of left marked anodyne maps in `MarkedOver T`
  detects the right lifting property.
* `leftMarkedAnodyneOver_rlp_base_iff`: an object `Z` lifts against all left marked anodyne maps if
  and only if `Z ⟶ S` is an inner fibration, the marked edges of `Z` are the coCartesian edges over
  `T`, and all edges in `T` have coCartesian lifts with a given source.
* The pushout tensor of a left marked anodyne map with a monomorphism, and the pushout tensor of a
  cofibration with a left anodyne map, are left marked anodyne.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open HigherToposTheory (IsCocartesianEdge MarkedSSet MarkedSSetOver)
open HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)}

variable (T) in
/-- The maps in `MarkedOver T` whose map of marked simplicial sets is left marked anodyne. -/
def leftMarkedAnodyneOver : MorphismProperty (MarkedOver T) :=
  leftMarkedAnodyne.inverseImage (forgetBase T)

/-! ### Lifting -/

/-- A map in `MarkedOver T` has the right lifting property for left marked anodyne maps in
`MarkedOver T` if and only if its map of marked simplicial sets has it for all left marked anodyne
maps. -/
theorem leftMarkedAnodyneOver_rlp_iff {X Y : MarkedOver T} (p : X ⟶ Y) :
    (leftMarkedAnodyneOver T).rlp p ↔ leftMarkedAnodyne.rlp p.hom.left :=
  rlp_inverseImage_forgetBase_iff _ p

variable (T) in
/-- A set of left marked anodyne maps in `MarkedOver T` detects the right lifting property for all
left marked anodyne maps in `MarkedOver T`. -/
theorem exists_generators_leftMarkedAnodyneOver : ∃ (G : MorphismProperty (MarkedOver T))
    (_ : IsSmall.{u} G), G ≤ leftMarkedAnodyneOver T ∧ G.rlp = (leftMarkedAnodyneOver T).rlp := by
  obtain ⟨G, _, hG, h⟩ := exists_generators_leftMarkedAnodyne.{u}
  refine ⟨G.inverseImage (forgetBase T), isSmall_inverseImage_forgetBase G,
    fun _ _ _ hi ↦ hG _ hi, ?_⟩
  ext X Y p
  rw [rlp_inverseImage_forgetBase_iff, leftMarkedAnodyneOver_rlp_iff, h]

/-! ### The terminal object -/

variable (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T)

/-- The simplicial set `S` with the marked edges `T`, as an object of `MarkedOver T`. -/
def base : MarkedOver T :=
  ⟨MarkedSSetOver.mk ⟨S, T, hT⟩ (𝟙 S), fun _ he ↦ he⟩

/-- The object `base hT` is terminal in `MarkedOver T`. -/
def isTerminalBase : IsTerminal (base hT) :=
  IsTerminal.ofUniqueHom
    (fun X ↦ ObjectProperty.homMk (Over.homMk ⟨X.obj.hom.hom, fun he ↦ X.property _ he⟩
      (MarkedSSet.hom_ext (Category.comp_id _))))
    fun X m ↦ hom_ext ((Category.comp_id _).symm.trans
      (congrArg MarkedSSet.Hom.hom (Over.w m.hom) : m.hom.left.hom ≫ 𝟙 S = X.obj.hom.hom))

/-- The map of simplicial sets that underlies a map to `base hT` is the structure map. -/
theorem hom_base {X : MarkedOver T} (f : X ⟶ base hT) : f.hom.left.hom = X.obj.hom.hom :=
  (Category.comp_id _).symm.trans (congrArg MarkedSSet.Hom.hom (Over.w f.hom))

/-- An object `Z` of `MarkedOver T` has the right lifting property for left marked anodyne maps if
and only if the map `Z ⟶ S` is an inner fibration, the marked edges of `Z` are the coCartesian edges
over `T`, and every edge in `T` that starts at the image of a vertex `x` has a marked lift that
starts at `x`. -/
theorem leftMarkedAnodyneOver_rlp_base_iff {Z : MarkedOver T} (f : Z ⟶ base hT) :
    (leftMarkedAnodyneOver T).rlp f ↔ InnerFibration Z.obj.hom.hom ∧
      Z.obj.left.marked =
        {e | e ≫ Z.obj.hom.hom ∈ T ∧ IsCocartesianEdge Z.obj.hom.hom e} ∧
      ∀ (x : (Δ[0] : SSet.{u}) ⟶ Z.obj.left.obj), ∀ e ∈ T,
        stdSimplex.δ 1 ≫ e = x ≫ Z.obj.hom.hom →
          ∃ e' ∈ Z.obj.left.marked, stdSimplex.δ 1 ≫ e' = x ∧ e' ≫ Z.obj.hom.hom = e := by
  rw [leftMarkedAnodyneOver_rlp_iff, leftMarkedAnodyne_rlp_iff, hom_base hT f, Set.ext_iff]
  rfl

/-! ### Pushout tensors -/

section

variable {A B : MarkedOver T} {K L : SSet.{u}} {i : A ⟶ B} {j : K ⟶ L}

/-- A pushout tensor in `MarkedOver T` is a pushout product of marked simplicial sets. -/
private def forgetPushout [(forgetBase T).IsLeftAdjoint] (P : (tensor T).PushoutObjObj i j) :
    (curriedTensor MarkedSSet.{u}).PushoutObjObj i.hom.left (sharp.map j) where
  pt := (forgetBase T).obj P.pt
  inl := (forgetBase T).map P.inl
  inr := (forgetBase T).map P.inr
  isPushout := P.isPushout.map (forgetBase T)
  ι := (forgetBase T).map P.ι
  inl_ι := ((forgetBase T).map_comp _ _).symm.trans (congrArg (forgetBase T).map P.inl_ι)
  inr_ι := ((forgetBase T).map_comp _ _).symm.trans (congrArg (forgetBase T).map P.inr_ι)

include hT

/-- The pushout tensor of a left marked anodyne map and a monomorphism of simplicial sets is left
marked anodyne. -/
theorem leftMarkedAnodyneOver_pushoutObjObj (hi : leftMarkedAnodyneOver T i) [Mono j]
    (P : (tensor T).PushoutObjObj i j) : leftMarkedAnodyneOver T P.ι := by
  have := forgetBase_isLeftAdjoint hT
  exact leftMarkedAnodyne_pushoutObjObj hi ((cofibrations_iff _).2 ‹Mono j›) (forgetPushout P)

/-- The pushout tensor of a cofibration and a left anodyne map is left marked anodyne. -/
theorem leftMarkedAnodyneOver_pushoutObjObj' (hi : cofibrations T i)
    (hj : LeanFormalizations.Quasicategories.leftAnodyneExtensions j)
    (P : (tensor T).PushoutObjObj i j) : leftMarkedAnodyneOver T P.ι := by
  have := forgetBase_isLeftAdjoint hT
  exact leftMarkedAnodyne_pushoutObjObj' ((cofibrations_iff _).2 hi)
    (leftMarkedAnodyne_sharp_map j hj) (forgetPushout P)

end

/-- The tensor of a left marked anodyne map with a simplicial set is left marked anodyne. -/
theorem leftMarkedAnodyneOver_tensor {A B : MarkedOver T} {i : A ⟶ B}
    (hi : leftMarkedAnodyneOver T i) (K : SSet.{u}) :
    leftMarkedAnodyneOver T (((tensor T).map i).app K) :=
  leftMarkedAnodyne_whiskerRight hi (sharp.obj K)

/-- A left marked anodyne map in `MarkedOver T` is a cofibration. -/
theorem leftMarkedAnodyneOver_le_cofibrations : leftMarkedAnodyneOver T ≤ cofibrations T :=
  fun _ _ _ hi ↦ mono_hom_of_leftMarkedAnodyne hi

end HigherAlgebra.MarkedOver
