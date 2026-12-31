module

public import HASpec.Ch03.S01.S01.I007
import HigherToposTheory.Chapter4.PointwiseKanExtensionRelativeCells
import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity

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

set_option backward.isDefEq.respectTransparency false in
private theorem assembly
    (forward : ∀ {K X Y F G : SSet.{u}} (pbar : simplicialRightCone K ⟶ X)
      (t : X ⟶ HigherAlgebra.FinitePointed.nerve.{u}) (q : X ⟶ Y)
      (iX : F ⟶ X) (iY : G ⟶ Y) (v : F ⟶ G) [Mono iX] [Mono iY]
      (hv : v ≫ iY = iX ≫ q),
      trivialKanFibrations (fiberComparison (simplicialRightConeDiagram.app K) pbar q v hv) →
      JoinedLifting pbar q t fiberPoint) :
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
    -- The actual forward proof uses the fiber expressed over the ambient operad.
    exact (forward pbar tC qAct m l v hv hc) n f₀ fbar hq' htip hlastEq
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
