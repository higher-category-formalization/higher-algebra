module

public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.Quasicategory.CocartesianComparison
import HigherAlgebra.Quasicategory.CocartesianHomotopies
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.ColocalizingTransformation
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
-- For the private definitions `intervalEdge`, `prodCompStruct` and `pairEdge` and the lemma
-- `pairEdge_id_intervalEdge`, which describe the edges and triangles of a cylinder.
import all HigherAlgebra.Quasicategory.CocartesianFamilyExtension

/-!
# Restriction of maps over a base along a retract

Let `q : X ⟶ S` be a coCartesian fibration, and let `i : A ⟶ E` be a map over `S` with a retraction
`r : E ⟶ A`. The retraction need not lie over `S`. Let `H` be a natural transformation from `r ≫ i`
to the identity of `E` that is constant on `A`. We compare maps `A ⟶ X` over `S` that send a class
`W` of edges of `A` to coCartesian edges with maps `E ⟶ X` over `S` that send each edge whose image
under `r` is in `W` to a coCartesian edge. If `r` sends the components of `H` to edges in `W`, then
restriction along `i` is a categorical equivalence between the two
(`exists_categoricalEquivalence_cocartesianRestriction`).

The inverse sends a map `f : A ⟶ X` to the target of the coCartesian lift of the image of `H` in `S`
that starts at `r ≫ f`. The two composites are compared with the identity by the uniqueness of
pointwise coCartesian lifts.
-/

open CategoryTheory MonoidalCategory MonoidalClosed SSet Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift comp_lift lift_snd lift_fst lift_fst_assoc
  lift_whiskerRight whiskerRight_fst)
open HigherToposTheory.SliceClassification (homEdge_yoneda)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

variable {A E X S T U : SSet.{u}}

/-- A homotopy `h` on `E`, as a homotopy on `E ⊗ T` that is constant in `T`. -/
private def spread (T : SSet.{u}) (h : E ⊗ Δ[1] ⟶ E) :
    (E ⊗ T) ⊗ Δ[1] ⟶ E ⊗ T :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ h) (fst _ _ ≫ snd _ _)

private theorem spread_start (T : SSet.{u}) {b : E ⟶ E} (H : SSet.Homotopy b (𝟙 E)) :
    ι₀ ≫ spread T H.h = b ▷ T := by
  have h : ι₀ ≫ lift (fst (E ⊗ T) (Δ[1] : SSet.{u}) ≫ fst E T) (snd _ _) = fst E T ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  apply CartesianMonoidalCategory.hom_ext
  · simp only [spread, Category.assoc, lift_fst, whiskerRight_fst]
    rw [← Category.assoc, h, Category.assoc, H.h₀]
  · simp [spread]

private theorem spread_end (T : SSet.{u}) {b : E ⟶ E} (H : SSet.Homotopy b (𝟙 E)) :
    ι₁ ≫ spread T H.h = 𝟙 _ := by
  have h : ι₁ ≫ lift (fst (E ⊗ T) (Δ[1] : SSet.{u}) ≫ fst E T) (snd _ _) = fst E T ≫ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  apply CartesianMonoidalCategory.hom_ext
  · simp only [spread, Category.assoc, lift_fst, Category.id_comp]
    rw [← Category.assoc, h, Category.assoc, H.h₁, Category.comp_id]
  · simp [spread]

private theorem spread_fixed {i : A ⟶ E} {h : E ⊗ Δ[1] ⟶ E}
    (hf : i ▷ Δ[1] ≫ h = fst _ _ ≫ i) (T : SSet.{u}) :
    (i ▷ T) ▷ Δ[1] ≫ spread T h = fst _ _ ≫ i ▷ T := by
  have he : (i ▷ T) ▷ Δ[1] ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) =
      lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ i ▷ Δ[1] := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  apply CartesianMonoidalCategory.hom_ext
  · simp only [spread, Category.assoc, lift_fst, whiskerRight_fst]
    rw [← Category.assoc, he, Category.assoc, hf]
    simp
  · simp [spread]

private theorem spread_base (h : E ⊗ Δ[1] ⟶ E) (R : T ⟶ U) :
    (E ◁ R) ▷ Δ[1] ≫ spread U h ≫ fst E U = spread T h ≫ fst E T := by
  simp only [spread, lift_fst]
  rw [← Category.assoc, comp_lift]
  simp only [CartesianMonoidalCategory.whiskerRight_fst_assoc,
    CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.whiskerRight_snd]

private theorem spread_at (h : E ⊗ Δ[1] ⟶ E) (x : E _⦋0⦌) (t : T _⦋0⦌) :
    lift (SSet.const ((x,t) : (E ⊗ T) _⦋0⦌)) (𝟙 _) ≫ spread T h =
      (lift (SSet.const x) (𝟙 _) ≫ h) ≫ lift (𝟙 _) (SSet.const t) := by
  have h₁ : (SSet.const ((x,t) : (E ⊗ T) _⦋0⦌) : Δ[1] ⟶ _) ≫ fst E T = SSet.const x :=
    SSet.const_comp _ _
  have h₂ : (SSet.const ((x,t) : (E ⊗ T) _⦋0⦌) : Δ[1] ⟶ _) ≫ snd E T = SSet.const t :=
    SSet.const_comp _ _
  unfold spread
  rw [comp_lift, ← Category.assoc, comp_lift]
  simp only [lift_fst_assoc, CartesianMonoidalCategory.lift_snd, h₁, h₂]
  rw [comp_lift, Category.comp_id, SSet.comp_const]

/-- Homotopies with coCartesian components can be restricted. -/
private theorem isCocartesianEdge_whiskerRight_comp {q : X ⟶ S} {H : U ⊗ Δ[1] ⟶ X}
    (h : ∀ y : U _⦋0⦌, IsCocartesianEdge q (lift (SSet.const y) (𝟙 _) ≫ H))
    (j : T ⟶ U) (x : T _⦋0⦌) :
    IsCocartesianEdge q (lift (SSet.const x) (𝟙 _) ≫ j ▷ Δ[1] ≫ H) := by
  rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
  exact h _

/-- A family of maps gives a map to the simplicial set of maps over `a` that send the edges in `W`
to coCartesian edges if and only if its members have these properties. -/
private theorem exists_family_iff {a : A ⟶ S} {q : X ⟶ S} {P : (A ⟶ X) → Prop}
    (W : ((Δ[1] : SSet.{u}) ⟶ A) → Prop)
    (hP : ∀ f : A ⟶ X, f ≫ q = a →
      (P f ↔ ∀ e, W e → IsCocartesianEdge q (e ≫ f))) (F : A ⊗ T ⟶ X) :
    (∃ g : T ⟶ (mapsOverSubcomplex a q P : SSet.{u}), g ≫ mapsOverInclusion a q P = curry F) ↔
      F ≫ q = fst _ _ ≫ a ∧ ∀ t : T _⦋0⦌, ∀ e, W e →
        IsCocartesianEdge q (e ≫ lift (𝟙 A) (SSet.const t) ≫ F) := by
  rw [exists_comp_mapsOverInclusion_iff]
  apply and_congr_right
  intro h
  exact forall_congr' fun t => hP _ (by rw [Category.assoc, h, lift_fst_assoc, Category.id_comp])

/-- Let `Q` be a homotopy with coCartesian components. If its start sends the edge `e` to a
coCartesian edge, then so does its end. The proof uses the two triangles of the naturality square of
`Q` at `e`, which have the diagonal in common. -/
private theorem isCocartesianEdge_end_of_start {K X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} [InnerFibration p] (Q : K ⊗ Δ[1] ⟶ X)
    (hv : ∀ x : K _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ Q))
    (e : (Δ[1] : SSet.{u}) ⟶ K) (he : IsCocartesianEdge p (e ≫ ι₀ ≫ Q)) :
    IsCocartesianEdge p (e ≫ ι₁ ≫ Q) := by
  let h := intervalEdge.map e
  have along (s : (Δ[1] : SSet.{u}) _⦋0⦌) :
      SSet.yonedaEquiv.symm (pairEdge Q h (Edge.id s)).edge =
        e ≫ lift (𝟙 K) (SSet.const s) ≫ Q := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp,
      comp_lift, Category.comp_id, SSet.comp_const]
    refine congrArg (Q.app (op ⦋1⦌)) (Prod.ext ?_ ?_)
    · change e.app _ (SSet.yonedaEquiv (𝟙 _)) = SSet.yonedaEquiv e
      rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    · exact congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ ↦ (Δ[1] : SSet.{u}).map k.op s) (Subsingleton.elim _ _)
  have horiz : IsCocartesianEdge p (SSet.yonedaEquiv.symm
      (pairEdge Q h (Edge.id (stdSimplex.obj₀Equiv.symm 0))).edge) := by
    rw [along]
    exact he
  have vert (x : K _⦋0⦌) : IsCocartesianEdge p (SSet.yonedaEquiv.symm
      (pairEdge Q (Edge.id x) intervalEdge).edge) := by
    rw [pairEdge_id_intervalEdge]
    exact hv x
  have diag := (isCocartesianEdge_iff_of_compStruct (p := p) ((prodCompStruct
    (Edge.CompStruct.compId h) (Edge.CompStruct.idComp intervalEdge)).map Q) horiz).1 (vert _)
  have last := (isCocartesianEdge_iff_of_compStruct (p := p) ((prodCompStruct
    (Edge.CompStruct.idComp h) (Edge.CompStruct.compId intervalEdge)).map Q) (vert _)).2 diag
  exact (congrArg (IsCocartesianEdge p) (along (stdSimplex.obj₀Equiv.symm 1))).mp last

/-- A natural transformation in the base of a coCartesian fibration lifts to a natural
transformation with a given source and with coCartesian components. Its target sends an edge to a
coCartesian edge if its source does. -/
private theorem exists_homotopy_preserving {K X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : IsCocartesianFibration p) (F : K ⟶ X) (J : K ⊗ Δ[1] ⟶ S)
    (w : F ≫ p = ι₀ ≫ J) :
    ∃ (G : K ⟶ X) (H : SSet.Homotopy F G), H.h ≫ p = J ∧
      (∀ x : K _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H.h)) ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ K, IsCocartesianEdge p (e ≫ F) → IsCocartesianEdge p (e ≫ G) := by
  have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  obtain ⟨G, H, hH, hc⟩ := exists_homotopy_isCocartesianEdge hp F J w
  have hc' x := (congrArg (IsCocartesianEdge p) (homEdge_yoneda H x)).mp (hc x)
  refine ⟨G, H, hH, hc', fun e he ↦ ?_⟩
  rw [← H.h₁]
  exact isCocartesianEdge_end_of_start H.h hc' e (by rwa [H.h₀])

end

/-- Given a retraction with a homotopy from the section-retraction composite to the
identity fixed on the section, extend a family by coCartesian transport. Restriction
is an equivalence on maps carrying the specified edges to coCartesian edges, provided
the homotopy components retract to specified edges. -/
public theorem exists_categoricalEquivalence_cocartesianRestriction
    {A E X S : SSet.{u}} [X.Quasicategory] [S.Quasicategory]
    {a : A ⟶ S} {p : E ⟶ S} {q : X ⟶ S} (hq : IsCocartesianFibration q)
    (i : A ⟶ E) (r : E ⟶ A) (hi : i ≫ p = a) (hir : i ≫ r = 𝟙 A)
    (H : SSet.Homotopy (r ≫ i) (𝟙 E))
    (hfix : i ▷ (Δ[1] : SSet.{u}) ≫ H.h = fst _ _ ≫ i)
    (W : ((Δ[1] : SSet.{u}) ⟶ A) → Prop)
    (hH : ∀ x : E _⦋0⦌, W ((lift (SSet.const x) (𝟙 _) ≫ H.h) ≫ r))
    (P : (A ⟶ X) → Prop) (Q : (E ⟶ X) → Prop)
    (hP : ∀ f : A ⟶ X, f ≫ q = a →
      (P f ↔ ∀ e, W e → IsCocartesianEdge q (e ≫ f)))
    (hQ : ∀ f : E ⟶ X, f ≫ q = p →
      (Q f ↔ ∀ e, W (e ≫ r) → IsCocartesianEdge q (e ≫ f))) :
    ∃ R : (mapsOverSubcomplex p q Q : SSet.{u}) ⟶ (mapsOverSubcomplex a q P : SSet.{u}),
      R ≫ mapsOverInclusion a q P = mapsOverInclusion p q Q ≫ (pre i).app X ∧
      categoricalEquivalences R := by
  let M : SSet.{u} := mapsOverSubcomplex p q Q
  let B : SSet.{u} := mapsOverSubcomplex a q P
  let F := uncurry (mapsOverInclusion p q Q)
  let L := uncurry (mapsOverInclusion a q P)
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).mp hq).1
  let : M.Quasicategory := quasicategory_mapsOverSubcomplex p q Q
  let : B.Quasicategory := quasicategory_mapsOverSubcomplex a q P
  have hF := (exists_family_iff (fun e ↦ W (e ≫ r)) hQ F).1
    ⟨𝟙 M, (Category.id_comp _).trans (curry_uncurry _).symm⟩
  have hL := (exists_family_iff W hP L).1 ⟨𝟙 B, (Category.id_comp _).trans (curry_uncurry _).symm⟩
  obtain ⟨R, hR⟩ := exists_mapsOverSubcomplex_precomp (p := q) i hi (Q := Q) (Q' := P)
    fun f hf h ↦ (hP _ (by rw [Category.assoc, hf, hi])).2 fun e he ↦ by
      rw [← Category.assoc]
      exact (hQ f hf).1 h _ (by rwa [Category.assoc, hir, Category.comp_id])
  refine ⟨R, hR, ?_⟩
  -- Extend the universal B-family from A by transporting along H in the base.
  obtain ⟨G, K, wK, hK, pres⟩ :=
    exists_homotopy_preserving hq (r ▷ B ≫ L) (spread B H.h ≫ fst E B ≫ p) (by
      rw [← Category.assoc ι₀, spread_start B H, CartesianMonoidalCategory.whiskerRight_fst_assoc,
        Category.assoc r, hi, Category.assoc, hL.1,
        CartesianMonoidalCategory.whiskerRight_fst_assoc])
  obtain ⟨V, hV⟩ := (exists_family_iff (fun e ↦ W (e ≫ r)) hQ G).2 (by
    constructor
    · rw [← K.h₁, Category.assoc, wK, ← Category.assoc, spread_end B H, Category.id_comp]
    · intro t e he
      rw [← Category.assoc]
      apply pres
      rw [Category.assoc, ← Category.assoc (lift _ _), lift_whiskerRight, Category.id_comp]
      simpa only [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const] using
        hL.2 t (e ≫ r) he)
  have hR' : A ◁ R ≫ L = i ▷ M ≫ F := by
    rw [← uncurry_natural_left, hR, uncurry_pre_app]
  have hV' : E ◁ V ≫ F = G := by
    simpa only [uncurry_natural_left, uncurry_curry, F] using congrArg uncurry hV
  refine (categoricalEquivalences_iff_exists_inverse R).2 ⟨V, ?_, ?_⟩
  · -- On E compare the extension of the restriction with the given family applied to H.
    apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
    let K₁ : SSet.Homotopy ((r ≫ i) ▷ M ≫ F)
        (uncurry ((R ≫ V) ≫ mapsOverInclusion p q Q)) :=
      homotopyOfCylinder ((E ◁ R) ▷ Δ[1] ≫ K.h)
        (by rw [← Category.assoc, ι₀_comp, Category.assoc, K.h₀,
              ← Category.assoc, whisker_exchange, Category.assoc, hR',
              comp_whiskerRight, Category.assoc])
        (by rw [← Category.assoc, ι₁_comp, Category.assoc, K.h₁, Category.assoc,
              hV, uncurry_natural_left, uncurry_curry])
    let K₂ : SSet.Homotopy ((r ≫ i) ▷ M ≫ F) (uncurry (𝟙 M ≫ mapsOverInclusion p q Q)) :=
      homotopyOfCylinder (spread M H.h ≫ F)
        (by rw [← Category.assoc, spread_start M H])
        (by rw [← Category.assoc, spread_end M H, Category.id_comp, Category.id_comp])
    refine areHomotopic_of_cocartesian_lifts hq K₁ K₂ ?_
      (isCocartesianEdge_whiskerRight_comp hK (E ◁ R)) ?_
    · change ((E ◁ R) ▷ Δ[1] ≫ K.h) ≫ q = (spread M H.h ≫ F) ≫ q
      rw [Category.assoc, wK, Category.assoc, hF.1, ← Category.assoc (spread B H.h),
        ← Category.assoc, spread_base, Category.assoc]
    · rintro ⟨x,t⟩
      change IsCocartesianEdge q (_ ≫ spread M H.h ≫ F)
      rw [← Category.assoc, spread_at, Category.assoc]
      exact hF.2 t _ (hH x)
  · -- Over the section the homotopy is constant. Compare with the constant lift.
    apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
    let K₁ : SSet.Homotopy L (uncurry ((V ≫ R) ≫ mapsOverInclusion a q P)) :=
      homotopyOfCylinder ((i ▷ B) ▷ Δ[1] ≫ K.h)
        (by rw [← Category.assoc, ι₀_comp, Category.assoc, K.h₀, ← Category.assoc,
              ← comp_whiskerRight, hir, id_whiskerRight, Category.id_comp])
        (by
          rw [← Category.assoc, ι₁_comp, Category.assoc, K.h₁, Category.assoc, hR,
            uncurry_natural_left, uncurry_pre_app, ← Category.assoc, whisker_exchange,
            Category.assoc]
          exact congrArg (i ▷ B ≫ ·) hV'.symm)
    let K₂ : SSet.Homotopy L (uncurry (𝟙 B ≫ mapsOverInclusion a q P)) :=
      homotopyOfCylinder (fst _ _ ≫ L) (by rw [ι₀_fst_assoc])
        (by rw [ι₁_fst_assoc, Category.id_comp])
    refine areHomotopic_of_cocartesian_lifts hq K₁ K₂ ?_
      (isCocartesianEdge_whiskerRight_comp hK (i ▷ B)) ?_
    · change ((i ▷ B) ▷ Δ[1] ≫ K.h) ≫ q = (fst _ _ ≫ L) ≫ q
      rw [Category.assoc, wK, ← Category.assoc, spread_fixed hfix B, Category.assoc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, hi, Category.assoc, hL.1]
    · intro x
      change IsCocartesianEdge q (lift (SSet.const x) (𝟙 _) ≫ fst _ _ ≫ L)
      rw [lift_fst_assoc, SSet.const_comp]
      exact (isCocartesianEdge_iff_shared q _).2
        (LeanFormalizations.Quasicategories.isCocartesianEdge_const q _)

end HigherAlgebra.Quasicategory
