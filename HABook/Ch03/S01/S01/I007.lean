module

public import HASpec.Ch03.S01.S01.I007
import HigherToposTheory.Chapter4.PointwiseKanExtensionRelativeCells
import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import HigherAlgebra.FinitePointed.Active
import HigherToposTheory.Chapter2.OuterHornCategoricalEquivalence
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import LeanFormalizations.Quasicategories.InitialObjects
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.RightHornTerminalPrism
import all LeanFormalizations.Quasicategories.FilteredRightFibrationInitialFiber
import all HigherToposTheory.Chapter2.EquivalencePrismStages
import all HigherToposTheory.Chapter2.CocartesianEdges
import all HigherToposTheory.Chapter2.EquivalenceCylinderExtension
import all HigherToposTheory.Chapter2.HomotopySubcategories
import all LeanFormalizations.Quasicategories.InitialPrismFiberLift


/-!
# The lifting criterion for weak operadic colimits

The restricted comparison tests boundaries in the undercategory whose varying vertices
lie in the fiber over ⟨1⟩. Prefixing the point turns its boundary square in degree
`n` into a joined boundary square in degree `n + 1`, including `n = 0`.

For the converse we use the terminal collapse of the prism in HA Proposition 3.1.1.7,
pp. 319–321. On the prism of the face opposite the last vertex, the inner attachments
leave a first outer cell whose opposite face is already prescribed. The restricted
comparison fills the full boundary of that cell. The remaining prism is the opposite
of the initial prism filtration, with a degenerate edge over the final vertex.
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory SSet
open LeanFormalizations.Quasicategories
  (opBoundaryIso opBoundaryIso_hom_ι boundaryFirstVertex opEdgeMap
    existsUnique_standardCylinderInitialPrism_desc
    rightHornPrismClamp rightHornPrismClamp_lower rightHornPrismClamp_app_apply
    lastHornToBoundary boundaryToLastHorn boundaryToLastHorn_comp_ι lastHornBoundary_isPushout)

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories
  (prefixPointJoinBoundaryToBoundary prefixPointJoinBoundaryToBoundary_ι
    prefixPointJoinBoundary_isPushout prefixPointJoinStdIso prefixPointJoinStdIso_base
    prefixPointJoinStdIso_point simplicialJoinAssociator simplicialJoinAssociator_naturality
    simplicialJoinInl_comp_associator simplicialJoinMapInl_comp_associator)

universe u

namespace HABook

noncomputable section

private abbrev joinLeft (K : SSet.{u}) {A B : SSet.{u}} (j : A ⟶ B) :=
  simplicialJoinBifunctor.map (𝟙 K ×ₘ j)

private structure JoinedBoundary (K : SSet.{u}) (n : ℕ) where
  shape : simplicialJoin (simplicialRightCone K) Δ[n] ≅ simplicialJoin K Δ[n + 1]
  left : simplicialJoin (simplicialRightCone K) (∂Δ[n] : SSet.{u}) ⟶
    simplicialJoin K (∂Δ[n + 1] : SSet.{u})
  right : simplicialJoin K Δ[n] ⟶ simplicialJoin K (∂Δ[n + 1] : SSet.{u})
  pushout : IsPushout
    (simplicialJoinBifunctor.map (simplicialRightConeDiagram.app K ×ₘ 𝟙 (∂Δ[n] : SSet.{u})))
    (joinLeft K (∂Δ[n]).ι) left right
  left_ι : left ≫ joinLeft K (∂Δ[n + 1]).ι =
    joinLeft (simplicialRightCone K) (∂Δ[n]).ι ≫ shape.hom
  right_ι : right ≫ joinLeft K (∂Δ[n + 1]).ι =
    simplicialJoinBifunctor.map (simplicialRightConeDiagram.app K ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫
      shape.hom
  tip : simplicialJoinInl (simplicialRightCone K) (∂Δ[n] : SSet.{u}) ≫ left =
    joinLeft K (boundaryFirstVertexMap n)
  right_eq : right = joinLeft K (SSet.boundary.ι (0 : Fin (n + 2)))

set_option backward.isDefEq.respectTransparency false in
/-- The joined boundary consists of the prefixed boundary and the opposite face. The pushout
also holds when the unprefixed simplex is a point. -/
private def joinedBoundary (L : SSet.{u}) (n : ℕ) : JoinedBoundary L n := by
  let J := simplicialJoinFixedLeft L
  let P : SSet.{u} := Δ[0]
  let A : SSet.{u} := ∂Δ[n]
  let B : SSet.{u} := Δ[n]
  let j : A ⟶ B := (SSet.boundary n).ι
  let k : L ⟶ simplicialJoin L P := simplicialJoinInl L P
  let eA : simplicialJoin (simplicialJoin L P) A ≅ simplicialJoin L (simplicialJoin P A) :=
    simplicialJoinAssociator L P A
  let eB : simplicialJoin (simplicialJoin L P) B ≅ simplicialJoin L (simplicialJoin P B) :=
    simplicialJoinAssociator L P B
  let shape := eB ≪≫ J.mapIso (prefixPointJoinStdIso n)
  let boundary := J.map (SSet.boundary (n + 1)).ι
  let left := eA.hom ≫ J.map (prefixPointJoinBoundaryToBoundary n)
  let right := J.map (SSet.boundary.ι (0 : Fin (n + 2)))
  let : PreservesColimitsOfShape WalkingSpan J :=
    simplicialJoinFixedLeft_preservesConnectedColimits WalkingSpan L
  have po : IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 A))
      (simplicialJoinBifunctor.map (𝟙 L ×ₘ j)) left right := by
    refine ((prefixPointJoinBoundary_isPushout n).map J).of_iso'
      (Iso.refl _) eA (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.id_comp]
      exact (simplicialJoinMapInl_comp_associator L P A).symm
    · simp [j, J]
    · simp only [left, Iso.refl_hom, Category.comp_id]
    · simp [right]
  have hleft : left ≫ boundary = simplicialJoinBifunctor.map (𝟙 (simplicialJoin L P) ×ₘ j) ≫
      shape.hom := by
    have h : simplicialJoinBifunctor.map (𝟙 (simplicialJoin L P) ×ₘ j) ≫ eB.hom =
        eA.hom ≫ J.map (simplicialJoinBifunctor.map (𝟙 P ×ₘ j)) :=
      by
        have h := simplicialJoinAssociator_naturality (𝟙 L) (𝟙 P) j
        rw [← prod_id, LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id] at h
        exact h
    have hprefix : prefixPointJoinBoundaryToBoundary n ≫ (SSet.boundary (n + 1)).ι =
        simplicialJoinBifunctor.map (𝟙 P ×ₘ j) ≫ (prefixPointJoinStdIso n).hom :=
      prefixPointJoinBoundaryToBoundary_ι n
    change (eA.hom ≫ J.map (prefixPointJoinBoundaryToBoundary n)) ≫
      J.map (SSet.boundary (n + 1)).ι =
        simplicialJoinBifunctor.map (𝟙 (simplicialJoin L P) ×ₘ j) ≫
          eB.hom ≫ J.map (prefixPointJoinStdIso n).hom
    rw [Category.assoc, ← J.map_comp, hprefix, J.map_comp, ← Category.assoc eA.hom, ← h,
      Category.assoc]
  have hright : right ≫ boundary = simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ≫ shape.hom := by
    change J.map (SSet.boundary.ι (0 : Fin (n + 2))) ≫ J.map (SSet.boundary (n + 1)).ι =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ≫ eB.hom ≫ J.map (prefixPointJoinStdIso n).hom
    have hassoc : simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ≫ eB.hom =
        J.map (simplicialJoinInr P B) := simplicialJoinMapInl_comp_associator L P B
    rw [← Category.assoc, hassoc]
    have hbase : simplicialJoinInr P B ≫ (prefixPointJoinStdIso n).hom =
        SSet.stdSimplex.δ (0 : Fin (n + 2)) := prefixPointJoinStdIso_base n
    rw [← J.map_comp, ← J.map_comp, SSet.boundary.ι_ι, hbase]
  have hshape : simplicialJoinInl (simplicialJoin L P) B ≫ shape.hom =
      J.map (firstVertex (n + 1)) := by
    change simplicialJoinInl (simplicialJoin L P) B ≫ eB.hom ≫ J.map (prefixPointJoinStdIso n).hom =
      J.map (firstVertex (n + 1))
    have hassoc : simplicialJoinInl (simplicialJoin L P) B ≫ eB.hom =
        J.map (simplicialJoinInl P B) := simplicialJoinInl_comp_associator L P B
    rw [← Category.assoc, hassoc]
    have hpoint : simplicialJoinInl P B ≫ (prefixPointJoinStdIso n).hom =
        firstVertex (n + 1) := prefixPointJoinStdIso_point n
    rw [← J.map_comp, hpoint]
  have htip : simplicialJoinInl (simplicialJoin L P) A ≫ left = J.map (boundaryFirstVertexMap n) := by
    let : Mono boundary := simplicialJoin_map_mono (𝟙 L) (SSet.boundary (n + 1)).ι
    apply (cancel_mono boundary).1
    rw [Category.assoc, hleft, ← Category.assoc, simplicialJoinInl_naturality,
      Category.id_comp, hshape]
    change J.map _ = J.map _ ≫ J.map _
    rw [← J.map_comp, boundaryFirstVertexMap_ι]
  exact ⟨shape, left, right, po, hleft, hright, htip, rfl⟩

private abbrev UnderFiber {K X F : SSet.{u}} (f : K ⟶ X) (m : F ⟶ X) :=
  pullback m (simplicialUndercategoryProjection f)

private abbrev underJoin {K X A : SSet.{u}} {f : K ⟶ X} (a : A ⟶ simplicialUndercategory f) :=
  (simplicialUndercategoryHomEquiv f A a).val

private abbrev fiberJoin {K X F A : SSet.{u}} {f : K ⟶ X} {m : F ⟶ X}
    (a : A ⟶ UnderFiber f m) :=
  underJoin (a ≫ pullback.snd m (simplicialUndercategoryProjection f))

private theorem underJoin_inl {K X A : SSet.{u}} {f : K ⟶ X}
    (a : A ⟶ simplicialUndercategory f) : simplicialJoinInl K A ≫ underJoin a = f :=
  (simplicialUndercategoryHomEquiv f A a).property

private theorem fiberJoin_inr {K X F A : SSet.{u}} {f : K ⟶ X} {m : F ⟶ X}
    (a : A ⟶ UnderFiber f m) :
    simplicialJoinInr K A ≫ fiberJoin a = a ≫ pullback.fst _ _ ≫ m := by
  change simplicialJoinInr K A ≫ underJoin (a ≫ pullback.snd _ _) = _
  rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc, ← pullback.condition]

private theorem fiberJoin_comp {K X F A B : SSet.{u}} {f : K ⟶ X} {m : F ⟶ X}
    (a : B ⟶ UnderFiber f m) (j : A ⟶ B) :
    fiberJoin (j ≫ a) = joinLeft K j ≫ fiberJoin a := by
  simp only [fiberJoin, Category.assoc, simplicialUndercategoryHomEquiv_naturality]

private theorem fiberJoin_injective {K X F A : SSet.{u}} {f : K ⟶ X} {m : F ⟶ X}
    [Mono m] {a b : A ⟶ UnderFiber f m} (h : fiberJoin a = fiberJoin b) : a = b := by
  apply pullback.hom_ext
  · apply (cancel_mono m).1
    rw [Category.assoc, Category.assoc, ← fiberJoin_inr, ← fiberJoin_inr, h]
  · exact (simplicialUndercategoryHomEquiv f _).injective (Subtype.ext h)

private def toUnderFiber {K X F A : SSet.{u}} {f : K ⟶ X} {m : F ⟶ X}
    (g : simplicialJoin K A ⟶ X) (h : simplicialJoinInl K A ≫ g = f)
    (a : A ⟶ F) (ha : a ≫ m = simplicialJoinInr K A ≫ g) : A ⟶ UnderFiber f m :=
  pullback.lift a ((simplicialUndercategoryHomEquiv f A).symm ⟨g, h⟩) (by
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact ha)

private theorem fiberJoin_toUnderFiber {K X F A : SSet.{u}} {f : K ⟶ X} {m : F ⟶ X}
    (g : simplicialJoin K A ⟶ X) (h : simplicialJoinInl K A ≫ g = f)
    (a : A ⟶ F) (ha : a ≫ m = simplicialJoinInr K A ≫ g) :
    fiberJoin (toUnderFiber g h a ha) = g := by
  simp only [fiberJoin, underJoin, toUnderFiber, pullback.lift_snd, Equiv.apply_symm_apply]

private def restrictFiber {K L X F : SSet.{u}} (k : K ⟶ L) (f : L ⟶ X) (m : F ⟶ X) :
    UnderFiber f m ⟶ UnderFiber (k ≫ f) m :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫
    simplicialUndercategoryChange f k (𝟙 _) (by simp)) (by
      rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
        pullback.condition])

private def postFiber {K X Y F G : SSet.{u}} (f : K ⟶ X) {m : F ⟶ X} {l : G ⟶ Y}
    (q : X ⟶ Y) (v : F ⟶ G) (hv : v ≫ l = m ≫ q) :
    UnderFiber f m ⟶ UnderFiber (f ≫ q) l :=
  pullback.lift (pullback.fst _ _ ≫ v) (pullback.snd _ _ ≫
    simplicialUndercategoryChange f (𝟙 _) q (by simp)) (by
      rw [Category.assoc, Category.assoc, hv, simplicialUndercategoryChange_projection,
        ← Category.assoc, pullback.condition, Category.assoc])

private theorem fiberJoin_restrict {K L X F A : SSet.{u}} (k : K ⟶ L) {f : L ⟶ X}
    {m : F ⟶ X} (a : A ⟶ UnderFiber f m) :
    fiberJoin (a ≫ restrictFiber k f m) =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 A) ≫ fiberJoin a := by
  have h : (a ≫ restrictFiber k f m) ≫ pullback.snd _ _ =
      (a ≫ pullback.snd _ _) ≫ simplicialUndercategoryChange f k (𝟙 _) (by simp) := by
    rw [Category.assoc, restrictFiber, pullback.lift_snd, Category.assoc]
  change underJoin ((a ≫ restrictFiber k f m) ≫ pullback.snd _ _) = _
  rw [h]
  change (simplicialUndercategoryHomEquiv _ _ (_ ≫ simplicialUndercategoryChange f k (𝟙 _)
    (by simp))).val = _
  rw [simplicialUndercategoryHomEquiv_change, Category.comp_id]

private theorem fiberJoin_post {K X Y F G A : SSet.{u}} {f : K ⟶ X}
    {m : F ⟶ X} {l : G ⟶ Y} (q : X ⟶ Y) (v : F ⟶ G) (hv : v ≫ l = m ≫ q)
    (a : A ⟶ UnderFiber f m) :
    fiberJoin (a ≫ postFiber f q v hv) = fiberJoin a ≫ q := by
  have h : (a ≫ postFiber f q v hv) ≫ pullback.snd _ _ =
      (a ≫ pullback.snd _ _) ≫ simplicialUndercategoryChange f (𝟙 _) q (by simp) := by
    rw [Category.assoc, postFiber, pullback.lift_snd, Category.assoc]
  change underJoin ((a ≫ postFiber f q v hv) ≫ pullback.snd _ _) = _
  rw [h]
  change (simplicialUndercategoryHomEquiv _ _ (_ ≫ simplicialUndercategoryChange f (𝟙 _) q
    (by simp))).val = _
  rw [simplicialUndercategoryHomEquiv_change, ← prod_id]
  rw [simplicialJoinBifunctor.map_id (K, A)]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def fiberComparison {K L X Y F G : SSet.{u}} (k : K ⟶ L) (f : L ⟶ X)
    {m : F ⟶ X} {l : G ⟶ Y} [Mono l] (q : X ⟶ Y) (v : F ⟶ G)
    (hv : v ≫ l = m ≫ q) :
    UnderFiber f m ⟶ pullback (postFiber (k ≫ f) q v hv) (restrictFiber k (f ≫ q) l) :=
  pullback.lift (restrictFiber k f m) (postFiber f q v hv) (by
    apply fiberJoin_injective
    have hl := fiberJoin_restrict k (𝟙 (UnderFiber f m))
    have hr := fiberJoin_post q v hv (𝟙 (UnderFiber f m))
    rw [Category.id_comp] at hl hr
    rw [fiberJoin_post, hl, fiberJoin_restrict, hr, Category.assoc])

private abbrev lastVertex (n : ℕ) :
    (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last n))

private abbrev boundaryLastVertex (n : ℕ) :
    (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
  lastVertex n ≫ SSet.boundary.ι (0 : Fin (n + 2))

set_option backward.isDefEq.respectTransparency false in
/-- A joined lift with the first cone and the last vertex specified induces a lift of the
original boundary square for the restricted comparison. -/
private theorem comparison_of_joinedLifts {K X Y F G N : SSet.{u}}
    (pbar : simplicialRightCone K ⟶ X) {m : F ⟶ X} {l : G ⟶ Y} [Mono m] [Mono l]
    (q : X ⟶ Y) (v : F ⟶ G) (hv : v ≫ l = m ≫ q)
    (t : X ⟶ N) (w : (Δ[0] : SSet.{u}) ⟶ N)
    (hm : m ≫ t = SSet.stdSimplex.isTerminalObj₀.from F ≫ w)
    (hlift : ∀ (n : ℕ) (b : simplicialJoin K (∂Δ[n + 1] : SSet.{u}) ⟶ X)
      (g : simplicialJoin K Δ[n + 1] ⟶ Y),
      b ≫ q = joinLeft K (∂Δ[n + 1]).ι ≫ g →
      joinLeft K (boundaryFirstVertexMap n) ≫ b = pbar →
      boundaryLastVertex n ≫ simplicialJoinInr K (∂Δ[n + 1] : SSet.{u}) ≫ b ≫ t = w →
      ∃ f : simplicialJoin K Δ[n + 1] ⟶ X,
        joinLeft K (∂Δ[n + 1]).ι ≫ f = b ∧ f ≫ q = g) :
    trivialKanFibrations (fiberComparison (simplicialRightConeDiagram.app K) pbar q v hv) := by
  rw [trivialKanFibrations_iff]
  intro n
  constructor
  intro a c sq
  let k : K ⟶ simplicialRightCone K := simplicialRightConeDiagram.app K
  let sh := joinedBoundary K n
  let j := (∂Δ[n]).ι
  let cX := c ≫ pullback.fst _ _
  let cY := c ≫ pullback.snd _ _
  have hc : cX ≫ postFiber (k ≫ pbar) q v hv = cY ≫ restrictFiber k (pbar ≫ q) l := by
    dsimp only [cX, cY]
    simpa only [Category.assoc] using congrArg (c ≫ ·) (pullback.condition
      (f := postFiber (k ≫ pbar) q v hv) (g := restrictFiber k (pbar ≫ q) l))
  have haX : a ≫ restrictFiber k pbar m = j ≫ cX := by
    have h := congrArg (· ≫ pullback.fst _ _) sq.w
    simpa only [fiberComparison, Category.assoc, pullback.lift_fst, cX, j, k] using h
  have haY : a ≫ postFiber pbar q v hv = j ≫ cY := by
    have h := congrArg (· ≫ pullback.snd _ _) sq.w
    simpa only [fiberComparison, Category.assoc, pullback.lift_snd, cY, j, k] using h
  have glue : simplicialJoinBifunctor.map (k ×ₘ 𝟙 (∂Δ[n] : SSet.{u})) ≫ fiberJoin a =
      joinLeft K j ≫ fiberJoin cX := by
    rw [← fiberJoin_restrict, haX, fiberJoin_comp]
  let b := sh.pushout.desc (fiberJoin a) (fiberJoin cX) glue
  let g := sh.shape.inv ≫ fiberJoin cY
  have hb : b ≫ q = joinLeft K (∂Δ[n + 1]).ι ≫ g := by
    apply sh.pushout.hom_ext
    · simp only [← Category.assoc, b, sh.pushout.inl_desc, sh.left_ι, g]
      rw [Category.assoc, Category.assoc, sh.shape.hom_inv_id_assoc, ← fiberJoin_comp,
        ← haY, fiberJoin_post]
    · simp only [← Category.assoc, b, sh.pushout.inr_desc, sh.right_ι, g]
      rw [Category.assoc, Category.assoc, sh.shape.hom_inv_id_assoc, ← fiberJoin_restrict,
        ← hc, fiberJoin_post]
      rfl
  have ht : joinLeft K (boundaryFirstVertexMap n) ≫ b = pbar := by
    rw [← sh.tip, Category.assoc, sh.pushout.inl_desc]
    exact underJoin_inl _
  have hw : boundaryLastVertex n ≫ simplicialJoinInr K (∂Δ[n + 1] : SSet.{u}) ≫ b ≫ t = w := by
    have hinr : simplicialJoinInr K Δ[n] ≫ sh.right =
        SSet.boundary.ι 0 ≫ simplicialJoinInr K (∂Δ[n + 1] : SSet.{u}) := by
      rw [sh.right_eq]
      exact simplicialJoinInr_naturality (𝟙 K) (SSet.boundary.ι 0)
    calc
      _ = lastVertex n ≫ simplicialJoinInr K Δ[n] ≫ sh.right ≫ b ≫ t := by
        dsimp only [boundaryLastVertex]
        rw [Category.assoc, ← Category.assoc (SSet.boundary.ι 0), ← hinr, Category.assoc]
      _ = lastVertex n ≫ (cX ≫ pullback.fst _ _) ≫ m ≫ t := by
        rw [← Category.assoc sh.right, sh.pushout.inr_desc,
          ← Category.assoc (simplicialJoinInr K Δ[n]), fiberJoin_inr]
        simp only [Category.assoc]
      _ = w := by
        rw [hm]
        simp only [← Category.assoc]
        simpa only [Category.id_comp] using congrArg (· ≫ w)
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 Δ[0]))

  obtain ⟨f, hf, hq⟩ := hlift n b g hb ht hw
  let e := sh.shape.hom ≫ f
  have he : simplicialJoinInl (simplicialRightCone K) Δ[n] ≫ e = pbar := by
    have h := congrArg (simplicialJoinInl (simplicialRightCone K) (∂Δ[n] : SSet.{u}) ≫ ·)
      (show joinLeft (simplicialRightCone K) j ≫ e = fiberJoin a by
        rw [← Category.assoc, ← sh.left_ι, Category.assoc, hf, sh.pushout.inl_desc])
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp] at h
    exact h.trans (underJoin_inl _)
  have hr : simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫ e = fiberJoin cX := by
    rw [← Category.assoc, ← sh.right_ι, Category.assoc, hf, sh.pushout.inr_desc]
    rfl
  have hmE : (cX ≫ pullback.fst _ _) ≫ m =
      simplicialJoinInr (simplicialRightCone K) Δ[n] ≫ e := by
    rw [Category.assoc, ← fiberJoin_inr, ← hr, ← Category.assoc, simplicialJoinInr_naturality,
      Category.id_comp]
  let lift := toUnderFiber e he (cX ≫ pullback.fst _ _) hmE
  refine ⟨⟨⟨lift, ?_, ?_⟩⟩⟩
  · apply fiberJoin_injective
    rw [fiberJoin_comp, fiberJoin_toUnderFiber, ← Category.assoc, ← sh.left_ι,
      Category.assoc, hf, sh.pushout.inl_desc]
  · apply pullback.hom_ext
    · apply fiberJoin_injective
      rw [Category.assoc, fiberComparison, pullback.lift_fst, fiberJoin_restrict,
        fiberJoin_toUnderFiber, hr]
    · apply fiberJoin_injective
      rw [Category.assoc, fiberComparison, pullback.lift_snd, fiberJoin_post,
        fiberJoin_toUnderFiber, Category.assoc, hq, sh.shape.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The joined boundary fills when the simplex opposite the first vertex has a lift to
the chosen fiber. This is the comparison applied at the last cell of the first prism stage. -/
private theorem joinedLift_of_fiberFace {K X Y F G : SSet.{u}}
    (pbar : simplicialRightCone K ⟶ X) {m : F ⟶ X} {l : G ⟶ Y} [Mono m] [Mono l]
    (q : X ⟶ Y) (v : F ⟶ G) (hv : v ≫ l = m ≫ q)
    (hc : trivialKanFibrations (fiberComparison (simplicialRightConeDiagram.app K) pbar q v hv))
    (n : ℕ) {b : simplicialJoin K (∂Δ[n + 1] : SSet.{u}) ⟶ X}
    {g : simplicialJoin K Δ[n + 1] ⟶ Y}
    (hb : b ≫ q = joinLeft K (∂Δ[n + 1]).ι ≫ g)
    (ht : joinLeft K (boundaryFirstVertexMap n) ≫ b = pbar)
    (aF : (Δ[n] : SSet.{u}) ⟶ F)
    (haF : aF ≫ m = simplicialJoinInr K Δ[n] ≫ joinLeft K (SSet.boundary.ι 0) ≫ b) :
    ∃ f : simplicialJoin K Δ[n + 1] ⟶ X,
      joinLeft K (∂Δ[n + 1]).ι ≫ f = b ∧ f ≫ q = g := by
  let k : K ⟶ simplicialRightCone K := simplicialRightConeDiagram.app K
  let sh := joinedBoundary K n
  let j := (∂Δ[n]).ι
  let bL := sh.left ≫ b
  let bR := sh.right ≫ b
  let g' := sh.shape.hom ≫ g
  have hL : simplicialJoinInl (simplicialRightCone K) (∂Δ[n] : SSet.{u}) ≫ bL = pbar := by
    rw [← Category.assoc, sh.tip, ht]
  have hcompat : simplicialJoinBifunctor.map (k ×ₘ 𝟙 (∂Δ[n] : SSet.{u})) ≫ bL =
      joinLeft K j ≫ bR := by
    rw [← Category.assoc, ← Category.assoc, sh.pushout.w]
  have hR : simplicialJoinInl K Δ[n] ≫ bR = k ≫ pbar := by
    have h := congrArg (simplicialJoinInl K (∂Δ[n] : SSet.{u}) ≫ ·) hcompat
    simp only [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp] at h
    rw [Category.assoc, hL] at h
    exact h.symm
  have hLg : bL ≫ q = joinLeft (simplicialRightCone K) j ≫ g' := by
    rw [Category.assoc, hb, ← Category.assoc, sh.left_ι, Category.assoc]
  have hRg : bR ≫ q = simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫ g' := by
    rw [Category.assoc, hb, ← Category.assoc, sh.right_ι, Category.assoc]
  have hg' : simplicialJoinInl (simplicialRightCone K) Δ[n] ≫ g' = pbar ≫ q := by
    have h := congrArg
      (simplicialJoinInl (simplicialRightCone K) (∂Δ[n] : SSet.{u}) ≫ ·) hLg
    rw [← Category.assoc, hL, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp] at h
    exact h.symm
  have haR : aF ≫ m = simplicialJoinInr K Δ[n] ≫ bR := by
    rw [haF, ← sh.right_eq]
  have haL : (j ≫ aF) ≫ m = simplicialJoinInr (simplicialRightCone K) (∂Δ[n] : SSet.{u}) ≫ bL := by
    rw [Category.assoc, haR, ← Category.assoc j, ← simplicialJoinInr_naturality (𝟙 K),
      Category.assoc, ← hcompat, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  have haG : (aF ≫ v) ≫ l = simplicialJoinInr (simplicialRightCone K) Δ[n] ≫ g' := by
    rw [Category.assoc, hv, ← Category.assoc, haR, Category.assoc, hRg,
      ← Category.assoc (simplicialJoinInr K Δ[n]), simplicialJoinInr_naturality, Category.id_comp]
  let a := toUnderFiber bL hL (j ≫ aF) haL
  let cX := toUnderFiber bR hR aF haR
  let cY := toUnderFiber g' hg' (aF ≫ v) haG
  have hcart : cX ≫ postFiber (k ≫ pbar) q v hv = cY ≫ restrictFiber k (pbar ≫ q) l := by
    apply fiberJoin_injective
    rw [fiberJoin_post, fiberJoin_restrict, fiberJoin_toUnderFiber, fiberJoin_toUnderFiber, hRg]
  let c := pullback.lift cX cY hcart
  let ψ := fiberComparison k pbar q v hv
  have sq : CommSq a j ψ c := ⟨by
    apply pullback.hom_ext
    · apply fiberJoin_injective
      dsimp only [ψ, c]
      rw [Category.assoc, fiberComparison, pullback.lift_fst, Category.assoc, pullback.lift_fst,
        fiberJoin_restrict, fiberJoin_comp, fiberJoin_toUnderFiber, fiberJoin_toUnderFiber, hcompat]
    · apply fiberJoin_injective
      dsimp only [ψ, c]
      rw [Category.assoc, fiberComparison, pullback.lift_snd, Category.assoc, pullback.lift_snd,
        fiberJoin_post, fiberJoin_comp, fiberJoin_toUnderFiber, fiberJoin_toUnderFiber, hLg]⟩
  obtain ⟨lift⟩ := (((trivialKanFibrations_iff ψ).1 hc n).sq_hasLift sq).exists_lift
  let e := fiberJoin lift.l
  have eL : joinLeft (simplicialRightCone K) j ≫ e = bL := by
    rw [← fiberJoin_comp, lift.fac_left, fiberJoin_toUnderFiber]
  have liftX : lift.l ≫ restrictFiber k pbar m = cX := by
    have h := congrArg (· ≫ pullback.fst _ _) lift.fac_right
    simpa only [Category.assoc, ψ, c, fiberComparison, pullback.lift_fst] using h
  have liftY : lift.l ≫ postFiber pbar q v hv = cY := by
    have h := congrArg (· ≫ pullback.snd _ _) lift.fac_right
    simpa only [Category.assoc, ψ, c, fiberComparison, pullback.lift_snd] using h
  have eR : simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫ e = bR := by
    rw [← fiberJoin_restrict, liftX, fiberJoin_toUnderFiber]
  have eG : e ≫ q = g' := by
    rw [← fiberJoin_post q v hv, liftY, fiberJoin_toUnderFiber]
  refine ⟨sh.shape.inv ≫ e, ?_, ?_⟩
  · apply sh.pushout.hom_ext
    · rw [← Category.assoc, sh.left_ι, Category.assoc, sh.shape.hom_inv_id_assoc, eL]
    · rw [← Category.assoc, sh.right_ι, Category.assoc, sh.shape.hom_inv_id_assoc, eR]
  · rw [Category.assoc, eG, sh.shape.inv_hom_id_assoc]

private abbrev fiberPoint : (Δ[0] : SSet.{u}) ⟶ HigherAlgebra.FinitePointed.nerve.{u} :=
  SSet.const (ComposableArrows.mk₀ (HigherAlgebra.FinitePointed.obj 1))

private theorem lastVertex_coface (n : ℕ) :
    lastVertex.{u} n ≫ SSet.stdSimplex.δ (0 : Fin (n + 2)) = lastVertex (n + 1) := by
  rw [SSet.const_comp]
  rfl

private abbrev JoinedLifting {K X Y N : SSet.{u}} (pbar : simplicialRightCone K ⟶ X)
    (q : X ⟶ Y) (t : X ⟶ N) (w : (Δ[0] : SSet.{u}) ⟶ N) :=
  ∀ (n : ℕ) (b : simplicialJoin K (∂Δ[n + 1] : SSet.{u}) ⟶ X)
    (g : simplicialJoin K Δ[n + 1] ⟶ Y),
    b ≫ q = joinLeft K (∂Δ[n + 1]).ι ≫ g →
    joinLeft K (boundaryFirstVertexMap n) ≫ b = pbar →
    boundaryLastVertex n ≫ simplicialJoinInr K (∂Δ[n + 1] : SSet.{u}) ≫ b ≫ t = w →
    ∃ f : simplicialJoin K Δ[n + 1] ⟶ X,
      joinLeft K (∂Δ[n + 1]).ι ≫ f = b ∧ f ≫ q = g

private theorem firstHorn_le_boundary (n : ℕ) :
    SSet.horn.{u} (n + 1) (0 : Fin (n + 2)) ≤ SSet.boundary (n + 1) := by
  rw [SSet.horn_eq_iSup, SSet.boundary_eq_iSup]
  exact iSup_le fun i ↦ le_iSup (fun j : Fin (n + 2) ↦ SSet.stdSimplex.face {j}ᶜ) i.val

private abbrev fromFirstHorn (n : ℕ) : (Λ[n + 1, 0] : SSet.{u}) ⟶ ∂Δ[n + 1] :=
  SSet.Subcomplex.homOfLE (firstHorn_le_boundary n)

private abbrev firstHornVertex (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ Λ[n + 1, 0] :=
  LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] (∂Δ[n] : SSet.{u}) ≫
    (LeanFormalizations.Quasicategories.prefixPointJoinBoundaryIso n).hom

set_option backward.isDefEq.respectTransparency false in
private theorem firstHornVertex_ι (n : ℕ) :
    firstHornVertex.{u} n ≫ (SSet.horn (n + 1) 0).ι = firstVertex (n + 1) := by
  dsimp only [firstHornVertex]
  rw [Category.assoc, LeanFormalizations.Quasicategories.prefixPointJoinBoundaryIso_hom_ι,
    ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
    Category.id_comp, prefixPointJoinStdIso_point]

set_option backward.isDefEq.respectTransparency false in
private theorem firstHornBoundaryPushout (n : ℕ) :
    IsPushout (firstOuterHornBaseBoundary.{u} n) (∂Δ[n]).ι (fromFirstHorn n) (SSet.boundary.ι 0) := by
  let e := LeanFormalizations.Quasicategories.prefixPointJoinBoundaryIso.{u} n
  refine (prefixPointJoinBoundary_isPushout n).of_iso' (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · change LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] (∂Δ[n] : SSet.{u}) =
        (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] (∂Δ[n] : SSet.{u}) ≫ e.hom) ≫ e.inv
    rw [Category.assoc, e.hom_inv_id, Category.comp_id]
  · simp
  · change e.inv ≫ prefixPointJoinBoundaryToBoundary n = fromFirstHorn n
    apply (cancel_mono (∂Δ[n + 1]).ι).1
    rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, prefixPointJoinBoundaryToBoundary_ι]
    have he := LeanFormalizations.Quasicategories.prefixPointJoinBoundaryIso_hom_ι.{u} n
    exact (congrArg (e.inv ≫ ·) he).symm.trans (e.inv_hom_id_assoc _)
  · simp

private theorem underJoin_comp {K X A B : SSet.{u}} {p : K ⟶ X}
    (a : B ⟶ simplicialUndercategory p) (j : A ⟶ B) :
    underJoin (j ≫ a) = joinLeft K j ≫ underJoin a :=
  simplicialUndercategoryHomEquiv_naturality p j a

private abbrev postUnder {K X Y : SSet.{u}} (p : K ⟶ X) (q : X ⟶ Y) :
    simplicialUndercategory p ⟶ simplicialUndercategory (p ≫ q) :=
  simplicialUndercategoryChange p (𝟙 K) q (by simp)

set_option backward.isDefEq.respectTransparency false in
private theorem underJoin_post {K X Y A : SSet.{u}} {p : K ⟶ X} (q : X ⟶ Y)
    (a : A ⟶ simplicialUndercategory p) : underJoin (a ≫ postUnder p q) = underJoin a ≫ q := by
  change (simplicialUndercategoryHomEquiv _ _ (_ ≫ simplicialUndercategoryChange p (𝟙 _) q
    (by simp))).val = _
  rw [simplicialUndercategoryHomEquiv_change, ← prod_id, simplicialJoinBifunctor.map_id,
    Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem fill_firstPrismCell {K X Y F G : SSet.{u}} (pbar : simplicialRightCone K ⟶ X)
    {m : F ⟶ X} {l : G ⟶ Y} [Mono m] [Mono l]
    (q : X ⟶ Y) (v : F ⟶ G) (hv : v ≫ l = m ≫ q)
    (hc : trivialKanFibrations (fiberComparison (simplicialRightConeDiagram.app K) pbar q v hv))
    (n : ℕ)
    (a : (Λ[n + 1, 0] : SSet.{u}) ⟶
      simplicialUndercategory (simplicialRightConeDiagram.app K ≫ pbar))
    (c : (Δ[n] : SSet.{u}) ⟶ simplicialUndercategory (simplicialRightConeDiagram.app K ≫ pbar))
    (g : (Δ[n + 1] : SSet.{u}) ⟶ simplicialUndercategory
      ((simplicialRightConeDiagram.app K ≫ pbar) ≫ q))
    (ha : a ≫ postUnder _ q = (SSet.horn (n + 1) 0).ι ≫ g)
    (hg : c ≫ postUnder _ q = SSet.stdSimplex.δ 0 ≫ g)
    (hs : firstOuterHornBaseBoundary n ≫ a = (∂Δ[n]).ι ≫ c)
    (hpoint : underJoin (firstHornVertex n ≫ a) = pbar)
    (cF : (Δ[n] : SSet.{u}) ⟶ F)
    (hF : cF ≫ m = c ≫ simplicialUndercategoryProjection _) :
    ∃ d : (Δ[n + 1] : SSet.{u}) ⟶
      simplicialUndercategory (simplicialRightConeDiagram.app K ≫ pbar),
      (SSet.horn (n + 1) 0).ι ≫ d = a ∧ SSet.stdSimplex.δ 0 ≫ d = c ∧
        d ≫ postUnder _ q = g := by
  let po := firstHornBoundaryPushout n
  let b := po.desc a c hs
  have wb : b ≫ postUnder _ q = (∂Δ[n + 1]).ι ≫ g := by
    apply po.hom_ext
    · rw [← Category.assoc, po.inl_desc, ha, ← Category.assoc, SSet.Subcomplex.homOfLE_ι]
    · rw [← Category.assoc, po.inr_desc, hg, ← Category.assoc, SSet.boundary.ι_ι]
  have h0 : boundaryFirstVertexMap n = firstHornVertex n ≫ fromFirstHorn n := by
    apply (cancel_mono (∂Δ[n + 1]).ι).1
    rw [boundaryFirstVertexMap_ι, Category.assoc, SSet.Subcomplex.homOfLE_ι, firstHornVertex_ι]
  have p0 : joinLeft K (boundaryFirstVertexMap n) ≫ underJoin b = pbar := by
    rw [← simplicialUndercategoryHomEquiv_naturality, h0, Category.assoc, po.inl_desc]
    exact hpoint
  have hb : underJoin b ≫ q = joinLeft K (∂Δ[n + 1]).ι ≫ underJoin g := by
    rw [← underJoin_post, wb]
    exact simplicialUndercategoryHomEquiv_naturality _ _ _
  have hF' : cF ≫ m =
      simplicialJoinInr K Δ[n] ≫ joinLeft K (SSet.boundary.ι 0) ≫ underJoin b := by
    rw [← simplicialUndercategoryHomEquiv_naturality, po.inr_desc,
      ← simplicialUndercategoryProjection_homEquiv, hF]
  obtain ⟨f, hf, hq⟩ := joinedLift_of_fiberFace pbar q v hv hc n hb p0 cF hF'
  have hrest : simplicialJoinInl K Δ[n + 1] ≫ f = simplicialRightConeDiagram.app K ≫ pbar := by
    have h := congrArg (simplicialJoinInl K (∂Δ[n + 1] : SSet.{u}) ≫ ·) hf
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp] at h
    exact h.trans (underJoin_inl b)
  let d := (simplicialUndercategoryHomEquiv _ _).symm ⟨f, hrest⟩
  have hd : underJoin d = f := by
    change ((simplicialUndercategoryHomEquiv _ _) ((simplicialUndercategoryHomEquiv _ _).symm _)).val = _
    rw [Equiv.apply_symm_apply]
  have hdB : (∂Δ[n + 1]).ι ≫ d = b := by
    apply (simplicialUndercategoryHomEquiv _ _).injective
    apply Subtype.ext
    change underJoin ((∂Δ[n + 1]).ι ≫ d) = underJoin b
    rw [underJoin_comp, hd, hf]
  refine ⟨d, ?_, ?_, ?_⟩
  · rw [← SSet.Subcomplex.homOfLE_ι (firstHorn_le_boundary n),
      Category.assoc, hdB, po.inl_desc]
  · rw [← SSet.boundary.ι_ι, Category.assoc, hdB, po.inr_desc]
  · apply (simplicialUndercategoryHomEquiv _ _).injective
    apply Subtype.ext
    change underJoin (d ≫ postUnder _ q) = underJoin g
    rw [underJoin_post, hd, hq]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem initialPrism_innerStages {U W : SSet.{u}} (p : U ⟶ W)
    [InnerFibration p] (n : ℕ) :
    HasLiftingProperty (initialPrismToStageOne.{u} n) p := by
  change HasLiftingProperty (SSet.Subcomplex.homOfLE (initialPrism_le_prismStage.{u} n 1)) p
  have h := hasLiftingProperty_initialPrism_le_prismStage p n n le_rfl
  rwa [show n + 1 - n = 1 by omega] at h

private theorem zeroPrismAttachingMap_ι (n : ℕ) :
    prismAttachingMap.{u} (0 : Fin (n + 1)) ≫ (prismStage n 1).ι =
      (SSet.horn (n + 1) 0).ι ≫ prismSimplex (0 : Fin (n + 1)) :=
  prismAttachingMap_comp_inclusion (0 : Fin (n + 1))

set_option backward.isDefEq.respectTransparency false in
private theorem initialPrism_horn_base (n : ℕ) :
    firstOuterHornBaseBoundary.{u} n ≫ prismAttachingMap (0 : Fin (n + 1)) =
      SSet.ι₁ ≫ SSet.Subcomplex.unionProd.ι₂ (∂Δ[n]) initialEndpoint ≫
        initialPrismToStageOne n := by
  apply (cancel_mono (prismStage n 1).ι).1
  have hi : SSet.Subcomplex.unionProd.ι₂ (∂Δ[n]) initialEndpoint ≫ (initialPrism n).ι =
      (∂Δ[n]).ι ▷ Δ[1] := SSet.Subcomplex.unionProd.ι₂_ι _ _
  rw [Category.assoc, zeroPrismAttachingMap_ι, ← Category.assoc (firstOuterHornBaseBoundary n),
    firstOuterHornBaseBoundary_ι, Category.assoc, prismSimplex_zero_topFace,
    Category.assoc, Category.assoc, initialPrismToStageOne_ι, hi, SSet.ι₁_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem initialPrism_horn_vertex (n : ℕ)
    (bottomIn : (Δ[n] : SSet.{u}) ⟶ initialPrism n)
    (hb : bottomIn ≫ (initialPrism n).ι = SSet.ι₀) :
    firstHornVertex.{u} n ≫ prismAttachingMap (0 : Fin (n + 1)) =
      firstVertex n ≫ bottomIn ≫ initialPrismToStageOne n := by
  apply (cancel_mono (prismStage n 1).ι).1
  rw [Category.assoc, zeroPrismAttachingMap_ι, ← Category.assoc (firstHornVertex n),
    firstHornVertex_ι, Category.assoc, Category.assoc, initialPrismToStageOne_ι, hb]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Extend across the inner cells on the missing face of the last horn and then
attach the first outer cell with its already prescribed top face. -/
private theorem fill_missingFacePrism {U W : SSet.{u}} (p : U ⟶ W) [InnerFibration p]
    (n : ℕ) (bottom top : (Δ[n] : SSet.{u}) ⟶ U)
    (side : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ U)
    (g : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ W)
    (hB : bottom ≫ p = SSet.ι₀ ≫ g)
    (hS : side ≫ p = ((∂Δ[n]).ι ▷ Δ[1]) ≫ g)
    (h₀ : SSet.ι₀ ≫ side = (∂Δ[n]).ι ≫ bottom)
    (h₁ : SSet.ι₁ ≫ side = (∂Δ[n]).ι ≫ top)
    (fillCell : ∀ a : (Λ[n + 1, 0] : SSet.{u}) ⟶ U,
      a ≫ p = (SSet.horn (n + 1) 0).ι ≫ prismSimplex (0 : Fin (n + 1)) ≫ g →
      firstOuterHornBaseBoundary n ≫ a = (∂Δ[n]).ι ≫ top →
      firstHornVertex n ≫ a = firstVertex n ≫ bottom →
      ∃ d : (Δ[n + 1] : SSet.{u}) ⟶ U,
        (SSet.horn (n + 1) 0).ι ≫ d = a ∧ SSet.stdSimplex.δ 0 ≫ d = top ∧
          d ≫ p = prismSimplex (0 : Fin (n + 1)) ≫ g) :
    ∃ f : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ U,
      SSet.ι₀ ≫ f = bottom ∧ SSet.ι₁ ≫ f = top ∧
        ((∂Δ[n]).ι ▷ Δ[1]) ≫ f = side ∧ f ≫ p = g := by
  let S := SSet.Subcomplex.unionProd.ι₂ (∂Δ[n]) initialEndpoint
  let B := SSet.Subcomplex.unionProd.ι₁ (∂Δ[n]) initialEndpoint
  have hSι : S ≫ (initialPrism n).ι = (∂Δ[n]).ι ▷ Δ[1] := SSet.Subcomplex.unionProd.ι₂_ι _ _
  have hBι : B ≫ (initialPrism n).ι = fst _ _ ≫ SSet.ι₀ := by
    have h := SSet.Subcomplex.unionProd.ι₁_ι (∂Δ[n]) initialEndpoint
    exact h.trans (LeanFormalizations.Quasicategories.whiskerLeft_lowerEndpoint _)
  obtain ⟨x, hx, _⟩ := existsUnique_standardCylinderInitialPrism_desc n bottom side h₀
  have hxB : B ≫ x = fst _ _ ≫ bottom := hx.1
  have hxS : S ≫ x = side := hx.2
  have hxg : x ≫ p = (initialPrism n).ι ≫ g := by
    apply (SSet.Subcomplex.unionProd.isPushout (∂Δ[n]) initialEndpoint).hom_ext
    · change B ≫ x ≫ p = B ≫ (initialPrism n).ι ≫ g
      rw [← Category.assoc, hxB, Category.assoc, hB, ← Category.assoc, ← hBι, Category.assoc]
    · change S ≫ x ≫ p = S ≫ (initialPrism n).ι ≫ g
      rw [← Category.assoc, hxS, hS, ← hSι, Category.assoc]
  obtain ⟨bIn, hIn, hInFst⟩ :=
    HigherToposTheory.EquivalenceCylinderBoundaryReduction.initialPrism_leftArm_bottom.{u} n
  let bottomIn := bIn ≫ B
  have hIn' : bottomIn ≫ (initialPrism n).ι = SSet.ι₀ := hIn
  have hxIn : bottomIn ≫ x = bottom := by
    rw [Category.assoc, hxB, ← Category.assoc, hInFst, Category.id_comp]
  let j := initialPrismToStageOne.{u} n
  have sq : CommSq x j p ((prismStage n 1).ι ≫ g) := ⟨by
    rw [← Category.assoc, initialPrismToStageOne_ι, hxg]⟩
  obtain ⟨L⟩ := ((initialPrism_innerStages p n).sq_hasLift sq).exists_lift
  let atHorn := prismAttachingMap.{u} (0 : Fin (n + 1))
  have hbHorn : (atHorn ≫ L.l) ≫ p = (SSet.horn (n + 1) 0).ι ≫ prismSimplex 0 ≫ g := by
    rw [Category.assoc, L.fac_right, ← Category.assoc, zeroPrismAttachingMap_ι,
      Category.assoc]
  have hbTop : firstOuterHornBaseBoundary n ≫ atHorn ≫ L.l = (∂Δ[n]).ι ≫ top := by
    rw [← Category.assoc, initialPrism_horn_base, Category.assoc, Category.assoc,
      L.fac_left, hxS, h₁]
  have hbPoint : firstHornVertex n ≫ atHorn ≫ L.l = firstVertex n ≫ bottom := by
    rw [← Category.assoc, initialPrism_horn_vertex n bottomIn hIn', Category.assoc,
      Category.assoc, L.fac_left, hxIn]
  obtain ⟨d, hd, hdt, hdg⟩ := fillCell (atHorn ≫ L.l) hbHorn hbTop hbPoint
  obtain ⟨f, hf, hd', ht'⟩ := exists_extension_prism_of_stageOne n L.l d hd
  have hInit : (initialPrism n).ι ≫ f = x := by
    rw [← initialPrismToStageOne_ι, Category.assoc, hf, L.fac_left]
  have hTop : SSet.ι₁ ≫ f = top := ht'.trans hdt
  have hSide : ((∂Δ[n]).ι ▷ Δ[1]) ≫ f = side := by
    rw [← hSι, Category.assoc, hInit, hxS]
  have hBottom : SSet.ι₀ ≫ f = bottom := by
    rw [← hIn', Category.assoc, hInit, hxIn]
  refine ⟨f, hBottom, hTop, hSide, ?_⟩
  have : IsIso (prismStage n 0).ι := by
    rw [prismStage_end]
    infer_instance
  apply (cancel_epi (prismStage n 0).ι).1
  apply (prismStage_isPushout.{u} (0 : Fin (n + 1))).hom_ext
  · have hι : (prismStage n 0).lift (prismSimplex (0 : Fin (n + 1)))
          (prismSimplex_range_le_stage _) ≫ (prismStage n 0).ι = prismSimplex 0 :=
      SSet.Subcomplex.lift_ι _ _
    rw [← Category.assoc, hι, ← Category.assoc, hd', hdg]
    rfl
  · have hι : SSet.Subcomplex.homOfLE (prismStage_step_le (0 : Fin (n + 1))) ≫
          (prismStage n 0).ι = (prismStage n 1).ι := SSet.Subcomplex.homOfLE_ι _
    rw [← Category.assoc, hι, ← Category.assoc, hf, L.fac_right]
    rfl

private abbrev simplexOpp (n : ℕ) := stdSimplex.opIso.{u} ⦋n⦌

private def prismOpp {A B : SSet.{u}} (e : A.op ≅ B) :
    (A ⊗ (Δ[1] : SSet.{u})).op ≅ B ⊗ Δ[1]  := by
  letI : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  exact (CartesianMonoidalCategory.prodComparisonIso SSet.opFunctor A Δ[1]) ≪≫
    tensorIso e (simplexOpp 1)

private theorem prismOpp_fst {A B : SSet.{u}} (e : A.op ≅ B) :
    (prismOpp e).hom ≫ fst B Δ[1] =
      opFunctor.map (fst A Δ[1]) ≫ e.hom := by
  simp [prismOpp, simplexOpp]

private theorem prismOpp_snd {A B : SSet.{u}} (e : A.op ≅ B) :
    (prismOpp e).hom ≫ snd B Δ[1] =
      opFunctor.map (snd A Δ[1]) ≫ (simplexOpp 1).hom := by
  simp [prismOpp, simplexOpp]

private theorem prismOpp_whisker {A B A' B' : SSet.{u}} (e : A.op ≅ B) (e' : A'.op ≅ B')
    (i : A ⟶ A') (j : B ⟶ B') (h : e.hom ≫ j = opFunctor.map i ≫ e'.hom) :
    (prismOpp e).hom ≫ (j ▷ Δ[1]) = opFunctor.map (i ▷ Δ[1]) ≫ (prismOpp e').hom := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, prismOpp_fst,
      Category.assoc, h, ← opFunctor.map_comp_assoc, ← whiskerRight_fst,
      opFunctor.map_comp_assoc, Category.assoc, prismOpp_fst]
  · rw [Category.assoc, whiskerRight_snd, prismOpp_snd, Category.assoc, prismOpp_snd,
      ← opFunctor.map_comp_assoc, whiskerRight_snd]

private theorem prismOpp_top {A B : SSet.{u}} (e : A.op ≅ B) :
    opFunctor.map (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) ≫ (prismOpp e).hom =
      e.hom ≫ (SSet.ι₀ : B ⟶ B ⊗ Δ[1]) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, prismOpp_fst, SSet.ι₀_fst, ← opFunctor.map_comp_assoc,
      SSet.ι₁_fst, Category.comp_id]
    rw [opFunctor.map_id, Category.id_comp]
  · simp only [Category.assoc, prismOpp_snd, ← opFunctor.map_comp_assoc, SSet.ι₁_snd,
      SSet.ι₀_snd, SSet.comp_const]
    rfl

private theorem prismOpp_const {A B : SSet.{u}} (e : A.op ≅ B)
    (a : A _⦋0⦌) (b : B _⦋0⦌) (hab : e.hom.app (op ⦋0⦌) (opObjEquiv.symm a) = b) :
    opEdgeMap (CartesianMonoidalCategory.lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u}))) ≫
      (prismOpp e).hom = CartesianMonoidalCategory.lift (SSet.const b) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, prismOpp_fst, lift_fst, opEdgeMap, ← opFunctor.map_comp_assoc]
    rw [← Category.assoc, show (simplexOpp 1).inv ≫ opFunctor.map
      (SSet.const a : (Δ[1] : SSet.{u}) ⟶ A) = SSet.const (opObjEquiv.symm a) from by rfl,
      SSet.const_comp, hab]
  · simp only [Category.assoc, prismOpp_snd, lift_snd, opEdgeMap, ← opFunctor.map_comp_assoc,
      ]
    rw [opFunctor.map_id, Category.id_comp, Iso.inv_hom_id]

private theorem opBoundaryIso_last (n : ℕ) :
    (opBoundaryIso (n + 1)).hom.app (op ⦋0⦌)
      (opObjEquiv.symm (LeanFormalizations.Quasicategories.boundaryLastVertex.{u} n)) =
        boundaryFirstVertex n := by
  apply Subtype.ext
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (opBoundaryIso_hom_ι.{u} (n + 1)) (op ⦋0⦌))
      (opObjEquiv.symm (LeanFormalizations.Quasicategories.boundaryLastVertex n))
  refine h.trans ?_
  apply stdSimplex.ext
  intro i
  exact Fin.rev_last (n + 1)

set_option backward.isDefEq.respectTransparency false in
private theorem initialPrism_edge_in_side (n : ℕ) :
    initialPrismVerticalEdge.{u} n =
      CartesianMonoidalCategory.lift (SSet.const (boundaryFirstVertex n)) (𝟙 Δ[1]) ≫
        Subcomplex.unionProd.ι₂ (boundary (n + 1)) initialEndpoint := by
  apply (cancel_mono (initialPrism (n + 1)).ι).1
  have hi : Subcomplex.unionProd.ι₂ (boundary (n + 1)) initialEndpoint ≫
      (initialPrism (n + 1)).ι = (boundary (n + 1)).ι ▷ Δ[1] :=
    Subcomplex.unionProd.ι₂_ι _ _
  rw [initialPrismVerticalEdge_ι, Category.assoc, hi]
  rfl

private theorem op_const_edge {A : SSet.{u}} (a : A _⦋0⦌) :
    opEdgeMap (SSet.const a : (Δ[1] : SSet.{u}) ⟶ A) = SSet.const (opObjEquiv.symm a) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The second prism stage is the opposite of the initial prism filtration. The final
vertical edge is degenerate, so the last horn fills by the coCartesian prism criterion
applied in the opposite. -/
private theorem extend_terminalPrism {U W : SSet.{u}} [W.Quasicategory] (p : U ⟶ W)
    [InnerFibration p] (n : ℕ)
    (top : (Δ[n + 1] : SSet.{u}) ⟶ U)
    (side : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ U)
    (g : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ W)
    (ht : top ≫ p = SSet.ι₁ ≫ g)
    (hs : side ≫ p = ((∂Δ[n + 1]).ι ▷ Δ[1]) ≫ g)
    (hw : SSet.ι₁ ≫ side = (∂Δ[n + 1]).ι ≫ top)
    (e : U _⦋0⦌)
    (he : CartesianMonoidalCategory.lift
      (SSet.const (LeanFormalizations.Quasicategories.boundaryLastVertex n)) (𝟙 Δ[1]) ≫ side =
        SSet.const e) :
    ∃ f : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ U,
      ((∂Δ[n + 1]).ι ▷ Δ[1]) ≫ f = side ∧ f ≫ p = g := by
  let m := n + 1
  let j := (∂Δ[n + 1]).ι
  let E := simplexOpp m
  let D := opBoundaryIso m
  let T := prismOpp E
  let S := prismOpp D
  let top' := E.inv ≫ opFunctor.map top
  let side' := S.inv ≫ opFunctor.map side
  let g' := T.inv ≫ opFunctor.map g
  have hT : (ι₀ : (Δ[m] : SSet.{u}) ⟶ Δ[m] ⊗ Δ[1]) ≫ T.inv =
      E.inv ≫ opFunctor.map (ι₁ : (Δ[m] : SSet.{u}) ⟶ Δ[m] ⊗ Δ[1]) := by
    rw [← cancel_mono T.hom, Category.assoc, T.inv_hom_id, Category.comp_id,
      Category.assoc, prismOpp_top, E.inv_hom_id_assoc]
  have hS : (ι₀ : (∂Δ[m] : SSet.{u}) ⟶ ∂Δ[m] ⊗ Δ[1]) ≫ S.inv =
      D.inv ≫ opFunctor.map (ι₁ : (∂Δ[m] : SSet.{u}) ⟶ ∂Δ[m] ⊗ Δ[1]) := by
    rw [← cancel_mono S.hom, Category.assoc, S.inv_hom_id, Category.comp_id,
      Category.assoc, prismOpp_top, D.inv_hom_id_assoc]
  have hJ : j ≫ E.inv = D.inv ≫ opFunctor.map j := by
    rw [← cancel_mono E.hom, Category.assoc, E.inv_hom_id, Category.comp_id,
      Category.assoc, ← opBoundaryIso_hom_ι, D.inv_hom_id_assoc]
  have hPrismJ : (j ▷ Δ[1]) ≫ T.inv = S.inv ≫ opFunctor.map (j ▷ Δ[1]) := by
    rw [← cancel_mono T.hom, Category.assoc, T.inv_hom_id, Category.comp_id,
      Category.assoc, ← prismOpp_whisker D E j j (opBoundaryIso_hom_ι m), S.inv_hom_id_assoc]
  have compat : ι₀ ≫ side' = j ≫ top' := by
    rw [← Category.assoc, hS, Category.assoc, ← opFunctor.map_comp, hw,
      opFunctor.map_comp, ← Category.assoc, ← hJ, Category.assoc]
  obtain ⟨a, ⟨haTop, haSide⟩, _⟩ :=
    existsUnique_standardCylinderInitialPrism_desc m top' side' compat
  change Subcomplex.unionProd.ι₁ (boundary m) initialEndpoint ≫ a = _ at haTop
  change Subcomplex.unionProd.ι₂ (boundary m) initialEndpoint ≫ a = _ at haSide
  let p' := opFunctor.map p
  have : InnerFibration p' := (innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
      (mem_innerFibrations p))
  have hcTop : top' ≫ p' = ι₀ ≫ g' := by
    rw [Category.assoc, ← opFunctor.map_comp, ht, opFunctor.map_comp,
      ← Category.assoc, ← hT, Category.assoc]
  have hcSide : side' ≫ p' = (j ▷ Δ[1]) ≫ g' := by
    rw [Category.assoc, ← opFunctor.map_comp, hs, opFunctor.map_comp,
      ← Category.assoc, ← hPrismJ, Category.assoc]
  have hi₁ : Subcomplex.unionProd.ι₁ (boundary m) initialEndpoint ≫ (initialPrism m).ι =
      fst _ _ ≫ ι₀ := by
    have h : Subcomplex.unionProd.ι₁ (boundary m) initialEndpoint ≫ (initialPrism m).ι =
        Δ[m] ◁ initialEndpoint.ι := Subcomplex.unionProd.ι₁_ι _ _
    rw [h]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [whiskerLeft_snd, Category.assoc, ι₀_snd, SSet.comp_const]
      apply SSet.hom_ext
      rintro ⟨⟨k⟩⟩
      apply ConcreteCategory.hom_ext
      intro z
      apply stdSimplex.ext
      intro a
      exact Finset.mem_singleton.mp ((stdSimplex.mem_face_iff _ _).1 z.2.property a)
  have hi₂ : Subcomplex.unionProd.ι₂ (boundary m) initialEndpoint ≫ (initialPrism m).ι =
      j ▷ Δ[1] := Subcomplex.unionProd.ι₂_ι _ _
  have hc : a ≫ p' = (initialPrism m).ι ≫ g' := by
    let po := Subcomplex.unionProd.isPushout (boundary m) initialEndpoint
    apply po.hom_ext
    · rw [← Category.assoc, haTop, Category.assoc, hcTop, ← Category.assoc
        (Subcomplex.unionProd.ι₁ (boundary m) initialEndpoint), hi₁, Category.assoc]
      rfl
    · rw [← Category.assoc, haSide, hcSide, ← Category.assoc
        (Subcomplex.unionProd.ι₂ (boundary m) initialEndpoint), hi₂]
  have he' : initialPrismVerticalEdge n ≫ a = SSet.const (opObjEquiv.symm e) := by
    have hflip := prismOpp_const D _ _ (opBoundaryIso_last n)
    have hf := congrArg (· ≫ S.inv) hflip
    rw [Category.assoc, S.hom_inv_id, Category.comp_id] at hf
    rw [initialPrism_edge_in_side, Category.assoc, haSide, ← Category.assoc, ← hf]
    exact (LeanFormalizations.Quasicategories.opEdgeMap_comp _ _).symm.trans
      ((congrArg opEdgeMap he).trans (op_const_edge e))
  have : W.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hpCart : IsPCocartesianEdge p' (SSet.const (opObjEquiv.symm e)) :=
    (isPCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const _ _)
  have sq : CommSq a (initialPrism m).ι p' g' := ⟨hc⟩
  obtain ⟨L⟩ := ((isPCocartesianEdge_iff_hasLift_initialPrism p' _).1 hpCart n sq he').exists_lift
  have hL : (j ▷ Δ[1]) ≫ L.l = side' := by
    have hi : Subcomplex.unionProd.ι₂ (boundary m) initialEndpoint ≫ (initialPrism m).ι =
        j ▷ Δ[1] := Subcomplex.unionProd.ι₂_ι _ _
    rw [← hi, Category.assoc, L.fac_left, haSide]
  let FF := SSet.opEquivalence.{u}.fullyFaithfulFunctor
  let f := FF.preimage (T.hom ≫ L.l)
  have hf : opFunctor.map f = T.hom ≫ L.l := FF.map_preimage _
  refine ⟨f, FF.map_injective ?_, FF.map_injective ?_⟩
  · change opFunctor.map ((j ▷ Δ[1]) ≫ f) = opFunctor.map side
    rw [Functor.map_comp, hf, ← Category.assoc, ← prismOpp_whisker D E j j (opBoundaryIso_hom_ι m),
      Category.assoc, hL, S.hom_inv_id_assoc]
  · change opFunctor.map (f ≫ p) = opFunctor.map g
    rw [Functor.map_comp, hf, Category.assoc, L.fac_right, T.hom_inv_id_assoc]

private abbrev terminalClamp (n : ℕ) :
    (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n + 1] := rightHornPrismClamp n (Fin.last (n + 1))

private abbrev terminalClampHorn (n : ℕ) := horn.{u} (n + 1) (Fin.last (n + 1))

private def hornLastPoint (n : ℕ) : (terminalClampHorn.{u} n : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), by
    apply (mem_horn_iff_notMem_range _ _).2
    refine ⟨0, by intro h; have := congrArg Fin.val h; simp at this, ?_⟩
    rintro ⟨i, hi⟩
    have k : Fin.last (n + 1) = 0 := hi
    have := congrArg Fin.val k
    simp at this⟩

set_option backward.isDefEq.respectTransparency false in
private def clampOnHorn (n : ℕ) :
    (terminalClampHorn.{u} n : SSet.{u}) ⊗ Δ[1] ⟶ (terminalClampHorn n : SSet.{u}) :=
  Subcomplex.lift ((terminalClampHorn n).ι ▷ Δ[1] ≫ terminalClamp n) (by
    rintro ⟨⟨d⟩⟩ _ ⟨z, rfl⟩
    obtain ⟨j, hne, hj⟩ := (mem_horn_iff_notMem_range _ _).1 z.1.property
    apply (mem_horn_iff_notMem_range _ _).2
    refine ⟨j, hne, ?_⟩
    rintro ⟨i, hi⟩
    change ((terminalClamp n).app (op ⦋d⦌) (z.1.val, z.2)) i = j at hi
    rw [rightHornPrismClamp_app_apply, max_eq_right (Fin.le_last _)] at hi
    split at hi
    · exact hj ⟨i, hi⟩
    · exact hne hi.symm)

private theorem clampOnHorn_ι (n : ℕ) :
    clampOnHorn.{u} n ≫ (terminalClampHorn n).ι =
      (terminalClampHorn n).ι ▷ Δ[1] ≫ terminalClamp n := Subcomplex.lift_ι _ _

set_option backward.isDefEq.respectTransparency false in
private theorem terminalClamp_upper (n : ℕ) :
    SSet.ι₁ ≫ terminalClamp.{u} n = SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  change ((terminalClamp n).app (op ⦋d⦌) (z, stdSimplex.const 1 1 _)) i = Fin.last (n + 1)
  rw [rightHornPrismClamp_app_apply]
  change (if (1 : Fin 2) = 0 then z i else max (z i) (Fin.last (n + 1))) = _
  simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, max_eq_right (Fin.le_last _)]

set_option backward.isDefEq.respectTransparency false in
private theorem terminalClamp_vertical (n : ℕ) :
    CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))))
        (𝟙 Δ[1]) ≫ terminalClamp.{u} n =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  change ((terminalClamp n).app (op ⦋d⦌)
    (stdSimplex.const (n + 1) (Fin.last (n + 1)) _, z)) i = Fin.last (n + 1)
  rw [rightHornPrismClamp_app_apply]
  change (if z i = 0 then Fin.last (n + 1) else max (Fin.last (n + 1)) (Fin.last (n + 1))) = _
  simp only [max_self, ite_self]

private theorem clampOnHorn_lower (n : ℕ) :
    SSet.ι₀ ≫ clampOnHorn.{u} n = 𝟙 _ := by
  apply (cancel_mono (terminalClampHorn n).ι).1
  rw [Category.assoc, clampOnHorn_ι, ← Category.assoc, SSet.ι₀_comp,
    Category.assoc, rightHornPrismClamp_lower, Category.comp_id, Category.id_comp]

private theorem clampOnHorn_upper (n : ℕ) :
    SSet.ι₁ ≫ clampOnHorn.{u} n = SSet.const (hornLastPoint n) := by
  apply (cancel_mono (terminalClampHorn n).ι).1
  rw [Category.assoc, clampOnHorn_ι, ← Category.assoc, SSet.ι₁_comp,
    Category.assoc, terminalClamp_upper, SSet.comp_const, SSet.const_comp]
  rfl

private theorem clampOnHorn_vertical (n : ℕ) :
    CartesianMonoidalCategory.lift (SSet.const (hornLastPoint n)) (𝟙 Δ[1]) ≫
      clampOnHorn.{u} n = SSet.const (hornLastPoint n) := by
  apply (cancel_mono (terminalClampHorn n).ι).1
  rw [Category.assoc, clampOnHorn_ι, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
  exact terminalClamp_vertical n

set_option backward.isDefEq.respectTransparency false in
private theorem lift_through_terminalPrism {U W : SSet.{u}} [W.Quasicategory]
    (p : U ⟶ W) [InnerFibration p] (n : ℕ)
    (b : (∂Δ[n + 1] : SSet.{u}) ⟶ U) (g : (Δ[n + 1] : SSet.{u}) ⟶ W)
    (hb : b ≫ p = (∂Δ[n + 1]).ι ≫ g)
    (critical : ∀ (a : (Λ[n + 1, 0] : SSet.{u}) ⟶ U),
      a ≫ p = (SSet.horn (n + 1) 0).ι ≫ prismSimplex (0 : Fin (n + 1)) ≫
        (SSet.stdSimplex.δ (Fin.last (n + 1)) ▷ Δ[1]) ≫ terminalClamp n ≫ g →
      firstOuterHornBaseBoundary n ≫ a =
        (∂Δ[n]).ι ≫ SSet.const (b.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n)) →
      firstHornVertex n ≫ a = boundaryFirstVertexMap n ≫ b →
      ∃ d : (Δ[n + 1] : SSet.{u}) ⟶ U,
        (SSet.horn (n + 1) 0).ι ≫ d = a ∧
        SSet.stdSimplex.δ 0 ≫ d =
          SSet.const (b.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n)) ∧
        d ≫ p = prismSimplex (0 : Fin (n + 1)) ≫
          (SSet.stdSimplex.δ (Fin.last (n + 1)) ▷ Δ[1]) ≫ terminalClamp n ≫ g) :
    ∃ f : (Δ[n + 1] : SSet.{u}) ⟶ U, (∂Δ[n + 1]).ι ≫ f = b ∧ f ≫ p = g := by
  let e := b.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n)
  let z : (Δ[n + 1] : SSet.{u}) ⟶ U := SSet.const e
  let top : (Δ[n] : SSet.{u}) ⟶ U := SSet.const e
  let i := (∂Δ[n + 1]).ι
  let t := lastHornToBoundary.{u} n
  let k := boundaryToLastHorn.{u} n
  let δ := SSet.stdSimplex.δ.{u} (Fin.last (n + 1))
  let face := SSet.boundary.ι.{u} (Fin.last (n + 1))
  let G := terminalClamp n ≫ g
  let oldSide := clampOnHorn n ≫ t ≫ b
  let Gface := (δ ▷ Δ[1]) ≫ G
  let wall := (k ▷ Δ[1]) ≫ oldSide
  have ht : t ≫ i = (terminalClampHorn n).ι := by
    dsimp only [t, i, lastHornToBoundary]
    rw [SSet.Subcomplex.homOfLE_ι]
  have hi : face ≫ i = δ := SSet.boundary.ι_ι _
  have he : t.app (op ⦋0⦌) (hornLastPoint n) =
      LeanFormalizations.Quasicategories.boundaryLastVertex n := by
    apply Subtype.ext
    rfl
  have hOld : oldSide ≫ p = (t ▷ Δ[1]) ≫ (i ▷ Δ[1]) ≫ G := by
    calc
      _ = (clampOnHorn n ≫ (terminalClampHorn n).ι) ≫ g := by
        simp only [oldSide, Category.assoc, hb, ← ht, i]
      _ = _ := by
        rw [clampOnHorn_ι, ← ht, comp_whiskerRight, Category.assoc, Category.assoc]
  have hOld₀ : SSet.ι₀ ≫ oldSide = t ≫ b := by
    rw [← Category.assoc, clampOnHorn_lower, Category.id_comp]
  have hOld₁ : SSet.ι₁ ≫ oldSide = t ≫ i ≫ z := by
    rw [← Category.assoc, clampOnHorn_upper, SSet.const_comp]
    change SSet.const (b.app (op ⦋0⦌) (t.app (op ⦋0⦌) (hornLastPoint n))) = _
    rw [he]
    simp only [z, e, SSet.comp_const]
  have hFace₀ : face ≫ b ≫ p = SSet.ι₀ ≫ Gface := by
    change face ≫ b ≫ p = SSet.ι₀ ≫ (δ ▷ Δ[1]) ≫ terminalClamp n ≫ g
    rw [hb, ← Category.assoc, hi, ← Category.assoc, SSet.ι₀_comp,
      Category.assoc, ← Category.assoc SSet.ι₀, rightHornPrismClamp_lower, Category.id_comp]
  have hWall : wall ≫ p = (∂Δ[n]).ι ▷ Δ[1] ≫ Gface := by
    change ((k ▷ Δ[1]) ≫ oldSide) ≫ p = _
    rw [Category.assoc, hOld]
    calc
      _ = ((k ≫ t ≫ i) ▷ Δ[1]) ≫ G := by simp only [comp_whiskerRight, Category.assoc]
      _ = _ := by rw [ht, boundaryToLastHorn_comp_ι, comp_whiskerRight, Category.assoc]
  have hWall₀ : SSet.ι₀ ≫ wall = (∂Δ[n]).ι ≫ face ≫ b := by
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, hOld₀, ← Category.assoc,
      (lastHornBoundary_isPushout n).w, Category.assoc]
  have hWall₁ : SSet.ι₁ ≫ wall = (∂Δ[n]).ι ≫ top := by
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, hOld₁]
    simp only [z, top, SSet.comp_const]
  have first_face : firstVertex n ≫ face = boundaryFirstVertexMap n := by
    apply (cancel_mono i).1
    rw [Category.assoc, hi, boundaryFirstVertexMap_ι]
    rfl
  obtain ⟨newSide, hn₀, hn₁, hnWall, hnG⟩ :=
    fill_missingFacePrism p n (face ≫ b) top wall Gface hFace₀ hWall hWall₀ hWall₁
      (by
        intro a ha hs hpt
        have hp : firstHornVertex n ≫ a = boundaryFirstVertexMap n ≫ b := by
          simpa only [← Category.assoc, first_face] using hpt
        exact critical a ha hs hp)
  let po := (lastHornBoundary_isPushout.{u} n).map (tensorRight (Δ[1] : SSet.{u}))
  let side := po.desc oldSide newSide hnWall.symm
  have sideOld : (t ▷ Δ[1]) ≫ side = oldSide := po.inl_desc _ _ _
  have sideNew : (face ▷ Δ[1]) ≫ side = newSide := po.inr_desc _ _ _
  have hSide : side ≫ p = (i ▷ Δ[1]) ≫ G := by
    apply po.hom_ext
    · change (t ▷ Δ[1]) ≫ side ≫ p = (t ▷ Δ[1]) ≫ (i ▷ Δ[1]) ≫ G
      rw [← Category.assoc, sideOld, hOld]
    · change (face ▷ Δ[1]) ≫ side ≫ p = (face ▷ Δ[1]) ≫ (i ▷ Δ[1]) ≫ G
      rw [← Category.assoc, sideNew, hnG, ← Category.assoc, ← comp_whiskerRight, hi]
  have side₀ : SSet.ι₀ ≫ side = b := by
    apply (lastHornBoundary_isPushout n).hom_ext
    · change t ≫ SSet.ι₀ ≫ side = t ≫ b
      rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc, sideOld, hOld₀]
    · change face ≫ SSet.ι₀ ≫ side = face ≫ b
      rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc, sideNew, hn₀]
  have side₁ : SSet.ι₁ ≫ side = i ≫ z := by
    apply (lastHornBoundary_isPushout n).hom_ext
    · change t ≫ SSet.ι₁ ≫ side = t ≫ i ≫ z
      rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, sideOld, hOld₁]
    · change face ≫ SSet.ι₁ ≫ side = face ≫ i ≫ z
      rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, sideNew, hn₁]
      simp only [z, top, SSet.comp_const]
  have hDeg : CartesianMonoidalCategory.lift
      (SSet.const (LeanFormalizations.Quasicategories.boundaryLastVertex n)) (𝟙 Δ[1]) ≫ side =
        SSet.const e := by
    have hw : CartesianMonoidalCategory.lift (SSet.const (hornLastPoint n)) (𝟙 Δ[1]) ≫
        (t ▷ Δ[1]) = CartesianMonoidalCategory.lift
          (SSet.const (LeanFormalizations.Quasicategories.boundaryLastVertex n)) (𝟙 Δ[1]) := by
      rw [lift_whiskerRight, SSet.const_comp, he]
    rw [← hw, Category.assoc, sideOld, ← Category.assoc, clampOnHorn_vertical,
      SSet.const_comp]
    change SSet.const (b.app (op ⦋0⦌) (t.app (op ⦋0⦌) (hornLastPoint n))) = _
    rw [he]
  have hz : z ≫ p = SSet.ι₁ ≫ G := by
    dsimp only [z, G, e]
    rw [← Category.assoc, terminalClamp_upper, SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const (ConcreteCategory.congr_hom (NatTrans.congr_app hb (op ⦋0⦌))
      (LeanFormalizations.Quasicategories.boundaryLastVertex n))
  obtain ⟨f, hf, hfp⟩ := extend_terminalPrism p n z side G hz hSide side₁ e hDeg
  refine ⟨SSet.ι₀ ≫ f, ?_, ?_⟩
  · rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc, hf, side₀]
  · rw [Category.assoc, hfp, ← Category.assoc, rightHornPrismClamp_lower, Category.id_comp]

open HigherAlgebra

private abbrev activePointed : MorphismProperty FinitePointed.{u} :=
  fun _ _ f ↦ f.toFun ⁻¹' {none} = {none}

local instance : activePointed.{u}.IsMultiplicative where
  id_mem X := by ext x; rfl
  comp_mem f g := FinitePointed.active_comp _ _ _ f g

private abbrev activeNerve := SSet.Subcomplex.range
  (nerveMap (wideSubcategoryInclusion activePointed.{u}))

private theorem mem_activeNerve {n : SimplexCategoryᵒᵖ} (σ : FinitePointed.nerve.{u}.obj n) :
    σ ∈ activeNerve.obj n ↔
      ∀ α : ⦋1⦌ ⟶ n.unop,
        ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
          FinitePointed.nerve.map α.op σ = ComposableArrows.mk₁ f ∧ activePointed f := by
  have hall : σ ∈ activeNerve.obj n ↔
      ∀ ⦃a b : Fin (n.unop.len + 1)⦄ (f : a ⟶ b), activePointed (σ.map f) := by
    constructor
    · rintro ⟨τ, rfl⟩ a b f
      exact (τ.map f).property
    · intro h
      let τ : (nerve (WideSubcategory activePointed)).obj n :=
        { obj a := ⟨σ.obj a⟩
          map f := ⟨σ.map f, h f⟩
          map_id a := WideSubcategory.hom_ext _ (σ.map_id a)
          map_comp f g := WideSubcategory.hom_ext _ (σ.map_comp f g) }
      refine ⟨τ, ?_⟩
      change τ ⋙ wideSubcategoryInclusion activePointed = σ
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
      intro a b f
      simp [τ]
      exact (Category.id_comp _).symm
  rw [hall]
  constructor
  · intro h α
    let τ : ComposableArrows FinitePointed.{u} 1 := FinitePointed.nerve.map α.op σ
    refine ⟨τ.obj 0, τ.obj 1, τ.hom, τ.mk₁_hom.symm, ?_⟩
    exact h _
  · intro h a b f
    obtain ⟨M, N, f', hf', ha⟩ := h (edgeOfOrdinalArrow f)
    rw [nerve_map_edgeOfOrdinalArrow] at hf'
    have key := congrArg (fun x : ComposableArrows FinitePointed.{u} 1 ↦ activePointed x.hom) hf'
    exact key.symm ▸ ha

private theorem innerFibration_activeNerve : SSet.InnerFibration activeNerve.{u}.ι := by
  let H := wideSubcategoryInclusion activePointed.{u}
  have : Mono (nerveMap H) :=
    LeanFormalizations.Quasicategories.nerveMap_mono_of_injective H
      (fun _ _ e ↦ WideSubcategory.ext e)
  have : IsIso (SSet.Subcomplex.toRange (nerveMap H)) := inferInstance
  let e := asIso (SSet.Subcomplex.toRange (nerveMap H))
  have he : activeNerve.ι = e.inv ≫ nerveMap H := by
    rw [← cancel_epi e.hom, e.hom_inv_id_assoc]
    exact SSet.Subcomplex.toRange_ι _
  rw [he, SSet.innerFibration_iff]
  exact SSet.innerFibrations.comp_mem _ _ (SSet.innerFibrations.of_isIso _)
    (innerFibration_nerveMap H).mem

set_option backward.isDefEq.respectTransparency false in
private theorem active_eq_preimage {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (S : X.Subcomplex)
    (hS : ∀ n s, s ∈ S.obj n ↔ ∀ α : ⦋1⦌ ⟶ n.unop,
      ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
        (SSet.yonedaEquiv.symm (X.map α.op s) ≫ p) = nerveEdge f ∧ activePointed f) :
    S = activeNerve.preimage p := by
  ext n s
  rw [hS]
  change _ ↔ p.app n s ∈ activeNerve.obj n
  rw [mem_activeNerve]
  apply forall_congr'
  intro α
  apply exists_congr
  intro M
  apply exists_congr
  intro N
  apply exists_congr
  intro f
  have hnat : p.app (op ⦋1⦌) (X.map α.op s) =
      FinitePointed.nerve.map α.op (p.app n s) :=
    ConcreteCategory.congr_hom (p.naturality α.op) s
  rw [← SSet.yonedaEquiv.injective.eq_iff, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hnat]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem innerFibration_activeRestriction {C O N : SSet.{u}} (q : C ⟶ O)
    (r : O ⟶ N) (S : N.Subcomplex) [SSet.InnerFibration q]
    (g : (S.preimage (q ≫ r) : SSet.{u}) ⟶ (S.preimage r : SSet.{u}))
    (hg : g ≫ (S.preimage r).ι = (S.preimage (q ≫ r)).ι ≫ q) :
    SSet.InnerFibration g := by
  let T := S.preimage r
  have e : S.preimage (q ≫ r) = T.preimage q := by ext n x; rfl
  have he : (SSet.Subcomplex.eqToIso e).hom ≫ (T.preimage q).ι = (S.preimage (q ≫ r)).ι := by
    rw [SSet.Subcomplex.eqToIso_hom, SSet.Subcomplex.homOfLE_ι]
  have hg' : g = (SSet.Subcomplex.eqToIso e).hom ≫ T.fromPreimage q := by
    apply (cancel_mono T.ι).1
    rw [hg, Category.assoc, SSet.Subcomplex.fromPreimage_ι, ← Category.assoc, he]
  rw [hg', SSet.innerFibration_iff]
  apply SSet.innerFibrations.comp_mem
  · exact SSet.innerFibrations.of_isIso _
  · exact SSet.innerFibrations.of_isPullback (T.isPullback_fromPreimage q).flip
      (SSet.mem_innerFibrations q)


private theorem activeQuasicategory {X : SSet.{u}} [X.Quasicategory]
    (p : X ⟶ FinitePointed.nerve.{u}) (S : X.Subcomplex)
    (h : S = activeNerve.preimage p) : (S : SSet.{u}).Quasicategory := by
  subst S
  have : SSet.InnerFibration (activeNerve.preimage p).ι :=
    (SSet.innerFibration_iff _).2 (SSet.innerFibrations.of_isPullback
      (activeNerve.isPullback_fromPreimage p) innerFibration_activeNerve.mem)
  exact SSet.quasicategory_of_innerFibration (activeNerve.preimage p).ι

private theorem activeRestriction_inner {C O : SSet.{u}} (q : C ⟶ O)
    (r : O ⟶ FinitePointed.nerve.{u}) [SSet.InnerFibration q] {S : C.Subcomplex} {T : O.Subcomplex}
    (hS : S = activeNerve.preimage (q ≫ r)) (hT : T = activeNerve.preimage r)
    (g : (S : SSet.{u}) ⟶ (T : SSet.{u})) (hg : g ≫ T.ι = S.ι ≫ q) :
    SSet.InnerFibration g := by
  subst S T
  exact innerFibration_activeRestriction q r activeNerve g hg

private theorem boundaryLastVertex_const (n : ℕ) :
    boundaryLastVertex.{u} n =
      SSet.const (LeanFormalizations.Quasicategories.boundaryLastVertex n) := by
  apply (cancel_mono (∂Δ[n + 1]).ι).1
  rw [Category.assoc, SSet.boundary.ι_ι, lastVertex_coface, SSet.const_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem joinedLifting_of_comparison {K X Y F G N : SSet.{u}} [Y.Quasicategory]
    (pbar : simplicialRightCone K ⟶ X) (q : X ⟶ Y) [SSet.InnerFibration q]
    {m : F ⟶ X} {l : G ⟶ Y} [Mono m] [Mono l]
    (v : F ⟶ G) (hv : v ≫ l = m ≫ q) (t : X ⟶ N) (w : (Δ[0] : SSet.{u}) ⟶ N)
    (fiberLift : ∀ x : (Δ[0] : SSet.{u}) ⟶ X, x ≫ t = w →
      ∃ xF : (Δ[0] : SSet.{u}) ⟶ F, xF ≫ m = x)
    (hpost : ∀ p : K ⟶ X, SSet.InnerFibration (postUnder p q))
    (hc : trivialKanFibrations (fiberComparison (simplicialRightConeDiagram.app K) pbar q v hv)) :
    JoinedLifting pbar q t w := by
  intro n b g hb ht hlast
  let k : K ⟶ simplicialRightCone K := simplicialRightConeDiagram.app K
  let p := k ≫ pbar
  let j := (∂Δ[n + 1]).ι
  have hbL : simplicialJoinInl K (∂Δ[n + 1] : SSet.{u}) ≫ b = p := by
    have hk : k ≫ joinLeft K (boundaryFirstVertexMap n) =
        simplicialJoinInl K (∂Δ[n + 1] : SSet.{u}) :=
      (simplicialJoinInl_naturality (𝟙 K) (boundaryFirstVertexMap n)).trans (Category.id_comp _)
    rw [← hk, Category.assoc, ht]
  have hgL : simplicialJoinInl K Δ[n + 1] ≫ g = p ≫ q := by
    have h := congrArg (simplicialJoinInl K (∂Δ[n + 1] : SSet.{u}) ≫ ·) hb
    rw [← Category.assoc, hbL, ← Category.assoc (simplicialJoinInl K (∂Δ[n + 1] : SSet.{u})),
      simplicialJoinInl_naturality, Category.id_comp] at h
    exact h.symm
  let b' := (simplicialUndercategoryHomEquiv p _).symm ⟨b, hbL⟩
  let g' := (simplicialUndercategoryHomEquiv (p ≫ q) _).symm ⟨g, hgL⟩
  let q' := postUnder p q
  have hb' : underJoin b' = b := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hg' : underJoin g' = g := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hsq : b' ≫ q' = j ≫ g' := by
    apply (simplicialUndercategoryHomEquiv (p ≫ q) _).injective
    apply Subtype.ext
    change underJoin (b' ≫ q') = underJoin (j ≫ g')
    rw [underJoin_post, underJoin_comp, hb', hg', hb]
  have : (simplicialUndercategory (p ≫ q)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have : SSet.InnerFibration q' := hpost p
  let z := b'.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n)
  let zX := (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _) ≫ simplicialUndercategoryProjection p
  have hzX : zX = boundaryLastVertex n ≫ simplicialJoinInr K (∂Δ[n + 1] : SSet.{u}) ≫ b := by
    have hh : (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _) = boundaryLastVertex n ≫ b' := by
      rw [boundaryLastVertex_const, SSet.const_comp]
    dsimp only [zX]
    rw [hh, Category.assoc, simplicialUndercategoryProjection_homEquiv]
    change boundaryLastVertex n ≫ simplicialJoinInr K (∂Δ[n + 1] : SSet.{u}) ≫ underJoin b' = _
    rw [hb']
  obtain ⟨zF, hzF⟩ := fiberLift zX (by rw [hzX, Category.assoc]; exact hlast)
  let aF : (Δ[n] : SSet.{u}) ⟶ F := SSet.stdSimplex.isTerminalObj₀.from _ ≫ zF
  have haF : aF ≫ m =
      (SSet.const z : (Δ[n] : SSet.{u}) ⟶ _) ≫ simplicialUndercategoryProjection p := by
    rw [Category.assoc, hzF]
    dsimp only [zX]
    rw [← Category.assoc, SSet.comp_const]
  obtain ⟨u, hu, hq⟩ := lift_through_terminalPrism q' n b' g' hsq (by
    intro a ha htop haFirst
    let γ := prismSimplex (0 : Fin (n + 1)) ≫
      (SSet.stdSimplex.δ (Fin.last (n + 1)) ▷ Δ[1]) ≫ terminalClamp n ≫ g'
    have hγ : (SSet.const z : (Δ[n] : SSet.{u}) ⟶ _) ≫ q' = SSet.stdSimplex.δ 0 ≫ γ := by
      have hl := congrArg
        ((SSet.const (LeanFormalizations.Quasicategories.boundaryLastVertex n) :
          (Δ[n] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u})) ≫ ·) hsq
      rw [← Category.assoc, SSet.const_comp, ← Category.assoc, SSet.const_comp] at hl
      dsimp only [γ]
      rw [← Category.assoc, prismSimplex_zero_topFace, ← Category.assoc, SSet.ι₁_comp,
        Category.assoc (SSet.stdSimplex.δ (Fin.last (n + 1))), ← Category.assoc SSet.ι₁, terminalClamp_upper,
        ← Category.assoc (SSet.stdSimplex.δ (Fin.last (n + 1))), SSet.comp_const]
      exact (SSet.const_comp _ _).trans (hl.trans (by rfl))
    have hpa : underJoin (firstHornVertex n ≫ a) = pbar := by
      rw [haFirst, underJoin_comp, hb', ht]
    exact fill_firstPrismCell pbar q v hv hc n a (SSet.const z) γ ha hγ htop hpa aF haF)
  refine ⟨underJoin u, ?_, ?_⟩
  · rw [← underJoin_comp, hu, hb']
  · rw [← underJoin_post, hq, hg']

set_option backward.isDefEq.respectTransparency false in
/-- Higher Algebra, Proposition 3.1.1.7. The joined boundary lifting criterion
for weak operadic colimit diagrams. -/
public theorem weakOperadicColimitLifting :
    HASpec.weakOperadicColimitLifting.{u} := by
  unfold HASpec.weakOperadicColimitLifting
  intro inert active ρ isInfinityOperad inertEdge activeEdge isOperadMap isOperadFibration actSub
    fiberOne fiberOneToAct underOneAct boundaryVertex O C hOq hCq r q hO hC hq qAct weak K pbar
  let tC := (actSub (q ≫ r)).ι ≫ (q ≫ r)
  let tO := (actSub r).ι ≫ r
  let m := fiberOneToAct (q ≫ r)
  let l := fiberOneToAct r
  have hqAct : qAct ≫ (actSub r).ι = (actSub (q ≫ r)).ι ≫ q := SSet.Subcomplex.lift_ι _ _
  have hl : l ≫ (actSub r).ι = pullback.fst r fiberPoint := SSet.Subcomplex.lift_ι _ _
  have hm : m ≫ (actSub (q ≫ r)).ι = pullback.fst (q ≫ r) fiberPoint := SSet.Subcomplex.lift_ι _ _
  have : Mono (fiberPoint.{u}) := ⟨fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have : Mono m := by
    have : Mono (m ≫ (actSub (q ≫ r)).ι) := hm.symm ▸ inferInstanceAs
      (Mono (pullback.fst (q ≫ r) fiberPoint))
    exact mono_of_mono m (actSub (q ≫ r)).ι
  have : Mono l := by
    have : Mono (l ≫ (actSub r).ι) := hl.symm ▸ inferInstanceAs (Mono (pullback.fst r fiberPoint))
    exact mono_of_mono l (actSub r).ι
  let v : fiberOne (q ≫ r) ⟶ fiberOne r :=
    pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have hv : v ≫ l = m ≫ qAct := by
    apply (cancel_mono (actSub r).ι).1
    rw [Category.assoc, hl, pullback.lift_fst, Category.assoc, hqAct, ← Category.assoc, hm]
  let ψ := fiberComparison (simplicialRightConeDiagram.app K) pbar qAct v hv
  change trivialKanFibrations ψ ↔ _
  have hfirst (n : ℕ) :
      boundaryVertex (n + 1) (Nat.succ_pos _) 0 = boundaryFirstVertexMap n := by
    apply (cancel_mono (∂Δ[n + 1]).ι).1
    rw [boundaryFirstVertexMap_ι]
    rfl
  have hlast (n : ℕ) :
      boundaryVertex (n + 1) (Nat.succ_pos _) (Fin.last (n + 1)) = boundaryLastVertex n := by
    apply (cancel_mono (∂Δ[n + 1]).ι).1
    change lastVertex (n + 1) = (lastVertex n ≫ SSet.boundary.ι 0) ≫ (∂Δ[n + 1]).ι
    rw [Category.assoc, SSet.boundary.ι_ι, lastVertex_coface]
  have hlastCondition (z : (Δ[0] : SSet.{u}) ⟶ HigherAlgebra.FinitePointed.nerve.{u}) :
      z = fiberPoint ↔ z.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
        ComposableArrows.mk₀ (HigherAlgebra.FinitePointed.obj 1) := by
    rw [← SSet.yonedaEquiv.injective.eq_iff, SSet.yonedaEquiv_const, ← Category.id_comp z,
      SSet.yonedaEquiv_comp]
    have key : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = SSet.stdSimplex.obj₀Equiv.symm 0 :=
      SSet.stdSimplex.ext _ _ (fun i ↦ Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm)
    simp only [key, Category.id_comp]
  constructor
  · intro hc n hn f₀ fbar hq' htip hlast'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hfirst] at htip
    rw [hlast] at hlast'
    have hlastEq := (hlastCondition _).2 hlast'
    have hCAct : actSub (q ≫ r) = activeNerve.preimage (q ≫ r) :=
      active_eq_preimage _ _ (by intro _ _; rfl)
    have hOAct : actSub r = activeNerve.preimage r :=
      active_eq_preimage _ _ (by intro _ _; rfl)
    have : SSet.InnerFibration q := SimplicialMap.IsCategoricalFibration.innerFibration hq.2
    have : SSet.InnerFibration qAct := activeRestriction_inner q r hCAct hOAct qAct hqAct
    have : (actSub r : SSet.{u}).Quasicategory := activeQuasicategory r _ hOAct
    have fiberLift (x : (Δ[0] : SSet.{u}) ⟶ (actSub (q ≫ r) : SSet.{u}))
        (hx : x ≫ tC = fiberPoint) :
        ∃ xF : (Δ[0] : SSet.{u}) ⟶ fiberOne (q ≫ r), xF ≫ m = x := by
      have hX : (x ≫ (actSub (q ≫ r)).ι) ≫ (q ≫ r) = (𝟙 Δ[0]) ≫ fiberPoint := by
        simpa only [Category.assoc, Category.id_comp] using hx
      let xF : (Δ[0] : SSet.{u}) ⟶ fiberOne (q ≫ r) :=
        pullback.lift (x ≫ (actSub (q ≫ r)).ι) (𝟙 Δ[0]) hX
      refine ⟨xF, (cancel_mono (actSub (q ≫ r)).ι).1 ?_⟩
      rw [Category.assoc, hm, pullback.lift_fst]
    exact joinedLifting_of_comparison pbar qAct v hv tC fiberPoint fiberLift
      (fun p ↦ innerFibration_simplicialUndercategoryPostcomp p qAct) hc
      n f₀ fbar hq' htip hlastEq
  · intro h
    have hm' : m ≫ tC = SSet.stdSimplex.isTerminalObj₀.from _ ≫ fiberPoint := by
      dsimp only [tC]
      rw [← Category.assoc, hm, pullback.condition]
      exact congrArg (· ≫ fiberPoint) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    apply comparison_of_joinedLifts pbar qAct v hv tC fiberPoint hm'
    intro n b g hb ht hz
    apply h (n + 1) (Nat.succ_pos _) b g hb
    · rwa [hfirst]
    · rw [hlast]
      exact (hlastCondition _).1 hz

end

end HABook
