module

public import HigherAlgebra.Quasicategories.JoinCylinder

/-!
# The collage of two maps with a common target

Let `i : A ⟶ B` and `g : Z ⟶ B` be maps of simplicial sets. The collage of `i` and `g` contains `A`
and `Z` as disjoint full subcategories, and its simplices from `A` to `Z` are the simplices of `B`
together with a lift of the front face to `A` and a lift of the back face to `Z`. So the maps from
an object `a` to an object `z` are the maps from `i a` to `g z` in `B`, and there are no maps in the
other direction. If `A`, `B` and `Z` are ∞-categories then the collage is an ∞-category.

If `i` is the identity of `B`, then the collage is described by the interval diagram
`CartesianIntervalCorrespondence.totalOver g` of the Higher Topos Theory library.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

variable {A B Z Z' X Y T T' : SSet.{u}} {i : A ⟶ B} {g : Z ⟶ B}

/-- The collage of two maps `i : A ⟶ B` and `g : Z ⟶ B`. -/
def collage (i : A ⟶ B) (g : Z ⟶ B) : SSet.{u} :=
  pullback ⋆[i, g] (joinCylinder B)

/-- The map from the collage to the join. -/
def collageToJoin (i : A ⟶ B) (g : Z ⟶ B) : collage i g ⟶ simplicialJoin A Z :=
  pullback.fst _ _

/-- The map from the collage to the common target. -/
def collageToBase (i : A ⟶ B) (g : Z ⟶ B) : collage i g ⟶ B :=
  pullback.snd _ _ ≫ fst _ _

/-- A map to the join and a map to the base are compatible if they define a map to the collage. -/
@[expose] def IsCollagePair (i : A ⟶ B) (g : Z ⟶ B) (t : T ⟶ simplicialJoin A Z)
    (b : T ⟶ B) : Prop :=
  lift b (t ≫ joinColor A Z) ≫ joinCylinder B = t ≫ ⋆[i, g]

private theorem collage_snd_snd (i : A ⟶ B) (g : Z ⟶ B) :
    pullback.snd ⋆[i, g] (joinCylinder B) ≫ snd _ _ = collageToJoin i g ≫ joinColor A Z := by
  rw [← joinCylinder_color, ← pullback.condition_assoc, map_joinColor]
  rfl

/-- The two projections of the collage are a pair of compatible maps. -/
theorem isCollagePair_collage (i : A ⟶ B) (g : Z ⟶ B) :
    IsCollagePair i g (collageToJoin i g) (collageToBase i g) := by
  refine Eq.trans ?_ (pullback.condition (f := ⋆[i, g]) (g := joinCylinder B)).symm
  refine congrArg (· ≫ joinCylinder B) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · exact CartesianMonoidalCategory.lift_fst _ _
  · exact (CartesianMonoidalCategory.lift_snd _ _).trans (collage_snd_snd i g).symm

/-- The composite of a compatible pair of maps with a map is a compatible pair. -/
theorem IsCollagePair.comp {t : T ⟶ simplicialJoin A Z} {b : T ⟶ B} (h : IsCollagePair i g t b)
    (a : T' ⟶ T) : IsCollagePair i g (a ≫ t) (a ≫ b) := by
  have e : lift (a ≫ b) ((a ≫ t) ≫ joinColor A Z) = a ≫ lift b (t ≫ joinColor A Z) := by
    rw [CartesianMonoidalCategory.comp_lift, Category.assoc]
  exact (congrArg (· ≫ joinCylinder B) e).trans (congrArg (a ≫ ·) h)

/-- The map to the collage given by compatible maps to the join and to the base. -/
def collageLift (t : T ⟶ simplicialJoin A Z) (b : T ⟶ B) (h : IsCollagePair i g t b) :
    T ⟶ collage i g :=
  pullback.lift t (lift b (t ≫ joinColor A Z)) (Eq.symm h)

/-- The projection to the join of the map to the collage given by a compatible pair. -/
@[reassoc (attr := simp)]
theorem collageLift_toJoin (t : T ⟶ simplicialJoin A Z) (b : T ⟶ B) (h : IsCollagePair i g t b) :
    collageLift t b h ≫ collageToJoin i g = t :=
  pullback.lift_fst _ _ _

/-- The projection to the base of the map to the collage given by a compatible pair. -/
@[reassoc (attr := simp)]
theorem collageLift_toBase (t : T ⟶ simplicialJoin A Z) (b : T ⟶ B) (h : IsCollagePair i g t b) :
    collageLift t b h ≫ collageToBase i g = b :=
  (pullback.lift_snd_assoc _ _ _ _).trans (CartesianMonoidalCategory.lift_fst _ _)

/-- Maps to the collage are equal if they agree after projection to the join and to the base. -/
@[ext]
theorem collage_hom_ext {f f' : T ⟶ collage i g}
    (h₁ : f ≫ collageToJoin i g = f' ≫ collageToJoin i g)
    (h₂ : f ≫ collageToBase i g = f' ≫ collageToBase i g) : f = f' := by
  refine pullback.hom_ext h₁ (CartesianMonoidalCategory.hom_ext _ _ h₂ ?_)
  have e {f : T ⟶ collage i g} : (f ≫ pullback.snd _ _) ≫ snd _ _ =
      (f ≫ collageToJoin i g) ≫ joinColor A Z :=
    congrArg (f ≫ ·) (collage_snd_snd i g)
  exact e.trans ((congrArg (· ≫ joinColor A Z) h₁).trans e.symm)

/-- The collage of maps of ∞-categories is an ∞-category. -/
instance quasicategory_collage [A.Quasicategory] [B.Quasicategory] [Z.Quasicategory] :
    (collage i g).Quasicategory := by
  have : (simplicialJoin A Z).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin A Z
  have : InnerFibration (collageToJoin i g) := by
    have := innerFibration_joinCylinder B
    exact (innerFibration_iff _).2 (innerFibrations.of_isPullback
      (IsPullback.of_hasPullback ⋆[i, g] (joinCylinder B)).flip ((innerFibration_iff _).1 this))
  exact quasicategory_of_innerFibration (collageToJoin i g)

/-- A map from a join to the base and lifts of its restrictions give a compatible pair. -/
private theorem isCollagePair_join {v : simplicialJoin X Y ⟶ B} {a : X ⟶ A} {z : Y ⟶ Z}
    (ha : simplicialJoinInl X Y ≫ v = a ≫ i) (hz : simplicialJoinInr X Y ≫ v = z ≫ g) :
    IsCollagePair i g ⋆[a, z] v := by
  rw [IsCollagePair, map_joinColor, lift_color_joinCylinder, ha, hz, ← Functor.map_comp]
  rfl

/-- The map from a join to the collage given by a map from the join to the base and by lifts of its
restrictions to both factors. -/
def collageOfJoin (v : simplicialJoin X Y ⟶ B) (a : X ⟶ A) (z : Y ⟶ Z)
    (ha : simplicialJoinInl X Y ≫ v = a ≫ i) (hz : simplicialJoinInr X Y ≫ v = z ≫ g) :
    simplicialJoin X Y ⟶ collage i g :=
  collageLift ⋆[a, z] v (isCollagePair_join ha hz)

/-- The inclusion of the first simplicial set into the collage. -/
def collageInl (i : A ⟶ B) (g : Z ⟶ B) : A ⟶ collage i g :=
  collageLift (simplicialJoinInl A Z) i (by
    rw [IsCollagePair, simplicialJoinInl_naturality]
    simpa using lift_joinCylinder_zero (𝟙 A) i _ ((Category.id_comp _).trans (inl_color A Z)))

/-- The inclusion of the second simplicial set into the collage. -/
def collageInr (i : A ⟶ B) (g : Z ⟶ B) : Z ⟶ collage i g :=
  collageLift (simplicialJoinInr A Z) g (by
    rw [IsCollagePair, simplicialJoinInr_naturality]
    simpa using lift_joinCylinder_one (𝟙 Z) g _ ((Category.id_comp _).trans (inr_color A Z)))

/-- The map between collages given by a map over the base. -/
def collageMap (i : A ⟶ B) {g : Z ⟶ B} {g' : Z' ⟶ B} (z : Z' ⟶ Z) (h : z ≫ g = g') :
    collage i g' ⟶ collage i g :=
  collageLift (collageToJoin i g' ≫ ⋆[𝟙 A, z]) (collageToBase i g') (by
    rw [IsCollagePair, Category.assoc, map_joinColor, Category.assoc, ← Functor.map_comp,
      prod_comp, Category.id_comp, h]
    exact isCollagePair_collage i g')

section

variable (i g)

/-- The projection to the join of the inclusion of `A`. -/
@[reassoc (attr := simp)]
theorem collageInl_toJoin : collageInl i g ≫ collageToJoin i g = simplicialJoinInl A Z :=
  collageLift_toJoin _ _ _

/-- The projection to the base of the inclusion of `A`. -/
@[reassoc (attr := simp)]
theorem collageInl_toBase : collageInl i g ≫ collageToBase i g = i :=
  collageLift_toBase _ _ _

/-- The projection to the join of the inclusion of `Z`. -/
@[reassoc (attr := simp)]
theorem collageInr_toJoin : collageInr i g ≫ collageToJoin i g = simplicialJoinInr A Z :=
  collageLift_toJoin _ _ _

/-- The projection to the base of the inclusion of `Z`. -/
@[reassoc (attr := simp)]
theorem collageInr_toBase : collageInr i g ≫ collageToBase i g = g :=
  collageLift_toBase _ _ _

end

/-- The projection to the join of the map to the collage given by a map from a join. -/
@[reassoc (attr := simp)]
theorem collageOfJoin_toJoin (v : simplicialJoin X Y ⟶ B) (a : X ⟶ A) (z : Y ⟶ Z)
    (ha : simplicialJoinInl X Y ≫ v = a ≫ i) (hz : simplicialJoinInr X Y ≫ v = z ≫ g) :
    collageOfJoin v a z ha hz ≫ collageToJoin i g = ⋆[a, z] :=
  collageLift_toJoin _ _ _

/-- The projection to the base of the map to the collage given by a map from a join. -/
@[reassoc (attr := simp)]
theorem collageOfJoin_toBase (v : simplicialJoin X Y ⟶ B) (a : X ⟶ A) (z : Y ⟶ Z)
    (ha : simplicialJoinInl X Y ≫ v = a ≫ i) (hz : simplicialJoinInr X Y ≫ v = z ≫ g) :
    collageOfJoin v a z ha hz ≫ collageToBase i g = v :=
  collageLift_toBase _ _ _

/-- The restriction of `collageOfJoin` to the first factor of the join. -/
@[reassoc (attr := simp)]
theorem inl_collageOfJoin (v : simplicialJoin X Y ⟶ B) (a : X ⟶ A) (z : Y ⟶ Z)
    (ha : simplicialJoinInl X Y ≫ v = a ≫ i) (hz : simplicialJoinInr X Y ≫ v = z ≫ g) :
    simplicialJoinInl X Y ≫ collageOfJoin v a z ha hz = a ≫ collageInl i g := by
  ext1
  · rw [Category.assoc, collageOfJoin_toJoin, simplicialJoinInl_naturality, Category.assoc,
      collageInl_toJoin]
  · rw [Category.assoc, collageOfJoin_toBase, ha, Category.assoc, collageInl_toBase]

/-- The restriction of `collageOfJoin` to the second factor of the join. -/
@[reassoc (attr := simp)]
theorem inr_collageOfJoin (v : simplicialJoin X Y ⟶ B) (a : X ⟶ A) (z : Y ⟶ Z)
    (ha : simplicialJoinInl X Y ≫ v = a ≫ i) (hz : simplicialJoinInr X Y ≫ v = z ≫ g) :
    simplicialJoinInr X Y ≫ collageOfJoin v a z ha hz = z ≫ collageInr i g := by
  ext1
  · rw [Category.assoc, collageOfJoin_toJoin, simplicialJoinInr_naturality, Category.assoc,
      collageInr_toJoin]
  · rw [Category.assoc, collageOfJoin_toBase, hz, Category.assoc, collageInr_toBase]

/-- A map from a join to the collage which preserves the factors is determined by its restrictions
and by the map to the base. -/
theorem collage_hom_ext_of_join {f f' : simplicialJoin X Y ⟶ collage i g} (a : X ⟶ A) (z : Y ⟶ Z)
    (ha : simplicialJoinInl X Y ≫ f = a ≫ collageInl i g)
    (hz : simplicialJoinInr X Y ≫ f = z ≫ collageInr i g)
    (ha' : simplicialJoinInl X Y ≫ f' = a ≫ collageInl i g)
    (hz' : simplicialJoinInr X Y ≫ f' = z ≫ collageInr i g)
    (h : f ≫ collageToBase i g = f' ≫ collageToBase i g) : f = f' := by
  refine collage_hom_ext (join_hom_ext a z ?_ ?_ ?_ ?_) h
  · rw [← Category.assoc, ha, Category.assoc, collageInl_toJoin]
  · rw [← Category.assoc, hz, Category.assoc, collageInr_toJoin]
  · rw [← Category.assoc, ha', Category.assoc, collageInl_toJoin]
  · rw [← Category.assoc, hz', Category.assoc, collageInr_toJoin]

/-- The map between collages is compatible with the projections to the joins. -/
@[reassoc (attr := simp)]
theorem collageMap_toJoin {g' : Z' ⟶ B} (z : Z' ⟶ Z) (h : z ≫ g = g') :
    collageMap i z h ≫ collageToJoin i g = collageToJoin i g' ≫ ⋆[𝟙 A, z] :=
  collageLift_toJoin _ _ _

/-- The map between collages is compatible with the projections to the base. -/
@[reassoc (attr := simp)]
theorem collageMap_toBase {g' : Z' ⟶ B} (z : Z' ⟶ Z) (h : z ≫ g = g') :
    collageMap i z h ≫ collageToBase i g = collageToBase i g' :=
  collageLift_toBase _ _ _

/-- The map between collages is compatible with the inclusions of `A`. -/
@[reassoc (attr := simp)]
theorem collageInl_map {g' : Z' ⟶ B} (z : Z' ⟶ Z) (h : z ≫ g = g') :
    collageInl i g' ≫ collageMap i z h = collageInl i g := by
  ext1
  · rw [Category.assoc, collageMap_toJoin, collageInl_toJoin_assoc, collageInl_toJoin,
      simplicialJoinInl_naturality, Category.id_comp]
  · simp

/-- The map between collages is compatible with the inclusions of `Z'` and `Z`. -/
@[reassoc (attr := simp)]
theorem collageInr_map {g' : Z' ⟶ B} (z : Z' ⟶ Z) (h : z ≫ g = g') :
    collageInr i g' ≫ collageMap i z h = z ≫ collageInr i g := by
  ext1
  · rw [Category.assoc, collageMap_toJoin, collageInr_toJoin_assoc, Category.assoc,
      collageInr_toJoin, simplicialJoinInr_naturality]
  · simp [h]

/-- The collage over `Z'` is the part of the collage over `Z` which lies over the join with `Z'`. -/
theorem isPullback_collageMap {g' : Z' ⟶ B} (z : Z' ⟶ Z) (h : z ≫ g = g') :
    IsPullback (collageMap i z h) (collageToJoin i g') (collageToJoin i g) ⋆[𝟙 A, z] := by
  let c {Z : SSet.{u}} (g : Z ⟶ B) : collage i g ⟶ B ⊗ Δ[1] := pullback.snd _ _
  have hc {Z : SSet.{u}} (g : Z ⟶ B) : IsPullback (c g) (collageToJoin i g) (joinCylinder B)
      ⋆[i, g] := (IsPullback.of_hasPullback ⋆[i, g] (joinCylinder B)).flip
  have e₁ : collageMap i z h ≫ c g = c g' := by
    refine CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans (collageMap_toBase z h)) ?_
    rw [Category.assoc, show c g ≫ snd _ _ = _ from collage_snd_snd i g, collageMap_toJoin_assoc,
      map_joinColor]
    exact (collage_snd_snd i g').symm
  have e₂ : ⋆[𝟙 A, z] ≫ ⋆[i, g] = ⋆[i, g'] := by
    rw [← Functor.map_comp, prod_comp, Category.id_comp, h]
  have big : IsPullback (collageMap i z h ≫ c g) (collageToJoin i g') (joinCylinder B)
      (⋆[𝟙 A, z] ≫ ⋆[i, g]) := by
    rw [e₁, e₂]
    exact hc g'
  exact big.of_right (collageMap_toJoin z h) (hc g)

end

end HigherAlgebra.Quasicategory
