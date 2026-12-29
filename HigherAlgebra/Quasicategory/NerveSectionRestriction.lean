module

public import HigherAlgebra.Quasicategory.DiscreteCommaLimits
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter2.OrdinaryCorrespondences
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
-- `natTransCylinderFunctor` is not exposed, and no lemma describes its value on a general arrow.
-- The proof of `natTransCylinderFunctor_collageUnit_comp` unfolds it.
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation

/-!
# Restriction of sections along a functor

Let `G : C ⥤ E` be a functor, and let `p : X ⟶ N(E)` be a categorical fibration. Suppose that for
every object `x` of `E` there is a family of arrows `f x j : x ⟶ G (c x j)` such that every arrow
`x ⟶ G d` factors in exactly one way through exactly one of them, and that limits relative to `p`
over these families are detected by cocartesian edges. Then a section of `p` that sends the arrows
`f x j` to cocartesian edges is determined by its restriction to `C`, up to a contractible choice
(`categoricalEquivalences_restriction_nerveMap`).

The functor `G` need not be fully faithful. So we replace `E` by the collage of `G`: its objects are
the objects of `E` and of `C`, and the arrows from `x` to `c` are the arrows `x ⟶ G c`. The category
`C` is a full subcategory of the collage, and `E` is a retract. The sections in question correspond
to the right Kan extensions from `C` to the collage.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge fullSubcategory nerveEdge
  nerveNatTransCylinder nerveVertex overMappingSpace simplicialLeftCone)
open HigherToposTheory.OrdinaryCorrespondence (Collage CollageHom Correspondence)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C E : Type u} [SmallCategory C] [SmallCategory E]

/-! ### The collage of a functor -/

section Collage

variable (G : C ⥤ E)

/-- The arrows `x ⟶ G c`. -/
private abbrev arrowsTo : Correspondence E C := (𝟭 Eᵒᵖ).prod G ⋙ Functor.hom E

/-- The inclusion of `E` in the collage. -/
private def collageLeft : E ⥤ Collage (arrowsTo G) where
  obj := .inl
  map f := f

/-- The inclusion of `C` in the collage. -/
private def collageRight : C ⥤ Collage (arrowsTo G) where
  obj := .inr
  map f := f

private instance : (collageRight G).Full := ⟨fun f ↦ ⟨f, rfl⟩⟩

private instance : (collageRight G).Faithful := ⟨fun h ↦ h⟩

private theorem collageRight_injective : Function.Injective (collageRight G).obj :=
  fun _ _ ↦ Sum.inr.inj

/-- The arrow of the collage from `x` to `c` that corresponds to an arrow `x ⟶ G c`. -/
private def collageArrow {x : E} {c : C} (f : x ⟶ G.obj c) :
    (collageLeft G).obj x ⟶ (collageRight G).obj c := f

private theorem collageLeft_map_comp_collageArrow {x y : E} {c : C} (g : x ⟶ y)
    (f : y ⟶ G.obj c) : (collageLeft G).map g ≫ collageArrow G f = collageArrow G (g ≫ f) := by
  change g ≫ f ≫ G.map (𝟙 c) = g ≫ f
  rw [G.map_id, Category.comp_id]

private theorem collageArrow_comp_collageRight_map {x : E} {c d : C} (f : x ⟶ G.obj c)
    (g : c ⟶ d) : collageArrow G f ≫ (collageRight G).map g = collageArrow G (f ≫ G.map g) := by
  change 𝟙 x ≫ f ≫ G.map g = f ≫ G.map g
  rw [Category.id_comp]

/-- The retraction of the collage to `E`. -/
private def collageRetraction : Collage (arrowsTo G) ⥤ E where
  obj
    | .inl x => x
    | .inr c => G.obj c
  map {a b} f := match a, b, f with
    | .inl _, .inl _, f => f
    | .inl _, .inr _, f => f
    | .inr _, .inr _, f => G.map f
  map_id := by
    rintro (x | c)
    · rfl
    · exact G.map_id c
  map_comp := by
    rintro (x | x) (y | y) (z | z) f g
    · rfl
    · exact collageLeft_map_comp_collageArrow G f g
    · exact PEmpty.elim g
    · exact collageArrow_comp_collageRight_map G f g
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · exact G.map_comp f g

/-- The arrows from `G c` to `c` in the collage. -/
private def collageUnit : (collageRight G ⋙ collageRetraction G) ⋙ collageLeft G ⟶
    collageRight G where
  app c := collageArrow G (𝟙 (G.obj c))
  naturality c d g := by
    refine (collageLeft_map_comp_collageArrow G (G.map g) (𝟙 _)).trans
      (Eq.trans ?_ (collageArrow_comp_collageRight_map G (𝟙 _) g).symm)
    rw [Category.comp_id, Category.id_comp]

private theorem natTransCylinderFunctor_collageUnit_comp :
    HigherToposTheory.natTransCylinderFunctor (collageUnit G) ⋙ collageRetraction G =
      CategoryTheory.Prod.fst C (ULift.{u} (Fin 2)) ⋙ collageRight G ⋙ collageRetraction G := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨c, ⟨i⟩⟩
    fin_cases i <;> rfl
  · rintro ⟨c, ⟨i⟩⟩ ⟨d, ⟨j⟩⟩ ⟨g, l⟩
    have hl : i ≤ j := l.down.down
    have h {x y : E} (k : x ⟶ y) : k ≫ 𝟙 y = 𝟙 x ≫ k ≫ 𝟙 y := (Category.id_comp _).symm
    fin_cases i <;> fin_cases j
    · exact ((collageRetraction G).map_comp ((collageLeft G).map (G.map g)) (𝟙 _)).trans (h _)
    · exact ((collageRetraction G).map_comp ((collageLeft G).map (G.map g))
        ((collageUnit G).app d)).trans (h _)
    · exact absurd hl (by decide)
    · exact ((collageRetraction G).map_comp ((collageRight G).map g) (𝟙 _)).trans
        ((congrArg (G.map g ≫ ·) (G.map_id d)).trans (h _))

/-- The homotopy of `collageUnit` lies over `E`. -/
private theorem nerveNatTransCylinder_collageUnit_comp :
    nerveNatTransCylinder (collageUnit G) ≫ nerveMap (collageRetraction G) =
      fst _ _ ≫ nerveMap (collageRight G) ≫ nerveMap (collageRetraction G) := by
  rw [HigherToposTheory.nerveNatTransCylinder_eq, Category.assoc, Category.assoc]
  exact congrArg (fun F ↦ (nerve C ◁ _) ≫ HigherToposTheory.nerveProdComparison C _ ≫ nerveMap F)
    (natTransCylinderFunctor_collageUnit_comp G)

private theorem nerveImage_vertexAt_iff (x : Collage (arrowsTo G)) :
    nerveImage (collageRight G) (vertexAt (nerveVertex x) 0) ↔ ∃ c, x = (collageRight G).obj c :=
  exists_congr fun _ ↦ ⟨fun h ↦ congrArg nerveEquiv h, fun h ↦ by subst h; rfl⟩

end Collage

/-! ### Edges in the image of a nerve -/

section Edges

variable {S X : SSet.{u}}

private theorem symm_edgeMk_map (K : nerve E ⟶ X) {a b : E} (f : a ⟶ b) :
    SSet.yonedaEquiv.symm ((nerve.edgeMk f).map K).edge = nerveEdge f ≫ K :=
  (SSet.yonedaEquiv_symm_comp _ _).symm

/-- A map from a nerve to a quasicategory sends isomorphisms to equivalences. -/
private theorem isIso_homMk_edgeMk_map [X.Quasicategory] (K : nerve E ⟶ X) {a b : E} (f : a ⟶ b)
    [IsIso f] : IsIso (homMk ((nerve.edgeMk f).map K)) := by
  have h := (HigherToposTheory.isIso_homMk_nerve_iff (nerve.edgeMk f)).2
    (by rwa [nerve.homEquiv_edgeMk])
  obtain ⟨i⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1 h
  exact (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 ⟨i.map K⟩

private theorem nonempty_compStruct_map (K : nerve E ⟶ X) {a b c : E} {f : a ⟶ b} {g : b ⟶ c}
    {h : a ⟶ c} (w : f ≫ g = h) : Nonempty (Edge.CompStruct ((nerve.edgeMk f).map K)
      ((nerve.edgeMk g).map K) ((nerve.edgeMk h).map K)) :=
  ((nerve.nonempty_compStruct_iff f g h).2 w).map fun τ ↦ τ.map K

/-- If a composite is cocartesian and its second factor is an equivalence, then its first factor is
cocartesian. -/
private theorem isCocartesianEdge_first [X.Quasicategory] [S.Quasicategory] {q : X ⟶ S}
    [InnerFibration q] {x y z : X _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (τ : Edge.CompStruct e f g) [hf : IsIso (homMk f)]
    (hg : IsCocartesianEdge q (SSet.yonedaEquiv.symm g.edge)) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge) := by
  obtain ⟨I⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct f).1 hf
  have : IsIso (homMk I.inv) :=
    (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.invStructInv⟩
  obtain ⟨ρ⟩ := nonempty_compStruct_iff.2
    (show homMk g ≫ homMk I.inv = homMk e by
      rw [← homMk_comp_homMk τ, Category.assoc, homMk_comp_homMk I.homInvId,
        HomotopyCategory.homMk_id, Category.comp_id])
  exact (isCocartesianEdge_iff_of_compStruct ρ hg).1 (isCocartesianEdge_of_isIso_homMk q I.inv)

end Edges

/-! ### Sections with cocartesian edges -/

/-- Let `p : X ⟶ N(E)` be a categorical fibration, and consider edges of `X` that are cocartesian
over `S`. Let `f x j : x ⟶ G (c x j)` be arrows such that every arrow `x ⟶ G d` factors in exactly
one way through exactly one of them. Suppose that every cone in `X` over `f x` with cocartesian
edges is a limit relative to `p`, that such cones exist for all families of targets, and that for
every object `d` of `C` one of the arrows from `G d` is the identity of `G d` up to an isomorphism
of `C`. Then restriction along `G` is an equivalence from the sections of `p` that send the arrows
`f x j` to cocartesian edges to the maps `N(C) ⟶ X` over `N(E)`. -/
theorem categoricalEquivalences_restriction_nerveMap {S X : SSet.{u}} [X.Quasicategory]
    [S.Quasicategory] {p : X ⟶ nerve E} (hp : categoricalFibrations p) {v : nerve E ⟶ S}
    [InnerFibration (p ≫ v)] (G : C ⥤ E) {J : E → Type u} {c : ∀ x, J x → C}
    (f : ∀ x j, x ⟶ G.obj (c x j))
    (hf : ∀ (x : E) (d : C) (g : x ⟶ G.obj d), ∃! y : Σ j, (c x j ⟶ d), f x y.1 ≫ G.map y.2 = g)
    (hG : ∀ d : C, ∃ (j : J (G.obj d)) (g : c _ j ⟶ d), IsIso g ∧ f _ j ≫ G.map g = 𝟙 _)
    (hlim : ∀ (x : E) (k : simplicialLeftCone (nerve (Discrete (J x))) ⟶ X),
      (∀ j, (discreteConeLeg j ≫ k) ≫ p = nerveEdge (f x j)) →
      (∀ j, IsCocartesianEdge (p ≫ v) (discreteConeLeg j ≫ k)) → IsRelativeLimitDiagram p k)
    (hex : ∀ (x : E) (z : J x → X _⦋0⦌),
      (∀ j, p.app (op ⦋0⦌) (z j) = nerveVertex (G.obj (c x j))) →
      ∃ (w : X _⦋0⦌) (g : J x → ((Δ[1] : SSet.{u}) ⟶ X)), p.app (op ⦋0⦌) w = nerveVertex x ∧
        ∀ j, stdSimplex.δ 1 ≫ g j = SSet.const w ∧ stdSimplex.δ 0 ≫ g j = SSet.const (z j) ∧
          g j ≫ p = nerveEdge (f x j) ∧ IsCocartesianEdge (p ≫ v) (g j))
    {Q : (nerve E ⟶ X) → Prop} (hQ : ∀ F, F ≫ p = 𝟙 _ →
      (Q F ↔ ∀ x j, IsCocartesianEdge (p ≫ v) (nerveEdge (f x j) ≫ F)))
    {θ : (mapsOverSubcomplex (𝟙 _) p Q : SSet.{u}) ⟶
      overMappingSpace (Over.mk (nerveMap G)) (Over.mk p)}
    (hθ : θ ≫ pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint (nerveMap G)) =
      mapsOverInclusion (𝟙 _) p Q ≫ (pre (nerveMap G)).app X) : categoricalEquivalences θ := by
  have : InnerFibration p := ((quasicategoryIsofibrations_iff p).1
    (categoricalFibrations_le_quasicategoryIsofibrations p hp)).1
  let i := nerveMap (collageLeft G)
  let r := nerveMap (collageRetraction G)
  let t := nerveMap (collageRight G)
  let T := nerveImage (collageRight G)
  -- the arrows of the collage that correspond to the arrows `f x j`
  let a (x : E) (j : J x) : (Δ[1] : SSet.{u}) ⟶ nerve (Collage (arrowsTo G)) :=
    nerveEdge (collageArrow G (f x j))
  have ha (x : E) (j : J x) : a x j ≫ r = nerveEdge (f x j) :=
    nerveEdge_comp_nerveMap (collageRetraction G) _
  have hout (x : OutsideVertex T) : ∃ y : E, x.val = nerveVertex ((collageLeft G).obj y) := by
    obtain ⟨b, hb⟩ : ∃ b, x.val = nerveVertex b := ⟨_, (nerveEquiv.symm_apply_apply x.val).symm⟩
    obtain y | d := b
    · exact ⟨y, hb⟩
    · exact (x.property (hb ▸ (nerveImage_vertexAt_iff G _).2 ⟨d, rfl⟩)).elim
  choose y hy using hout
  have h : ComputesRightKanExtensions T p r (p ≫ v) fun x ↦ a (y x) := by
    refine ⟨fun x ↦ ?_, fun x k _ hk hq ↦ ?_, fun x z hz ↦ ?_⟩
    · rw [hy x]
      exact isLeftAnodyneFamily_nerveEdge (collageRight_injective G) _ fun d g ↦ by
        refine (existsUnique_congr fun k ↦ ?_).2 (hf (y x) d g)
        rw [collageArrow_comp_collageRight_map]
        exact Iff.rfl
    · exact hlim (y x) k (fun j ↦ (hk j).trans (ha _ j)) hq
    · obtain ⟨w, g, hw, hg⟩ := hex (y x) z fun j ↦ by
        have h := hz j
        rw [ha, δ_zero_nerveEdge, SSet.const_comp] at h
        exact const_vertex_injective h
      refine ⟨w, g, hw.trans ?_, fun j ↦ ⟨(hg j).1, (hg j).2.1, (hg j).2.2.1.trans (ha _ j).symm,
        (hg j).2.2.2⟩⟩
      rw [hy x]
      exact ComposableArrows.ext₀ rfl
  have hsurj : Function.Surjective y := fun z ↦ by
    have hz : ¬ T (vertexAt (nerveVertex ((collageLeft G).obj z)) 0) := fun hz ↦ by
      obtain ⟨d, hd⟩ := (nerveImage_vertexAt_iff G _).1 hz
      cases hd
    exact ⟨⟨_, hz⟩, (Sum.inl.inj (congrArg nerveEquiv (hy ⟨_, hz⟩))).symm⟩
  let Q' (F : nerve (Collage (arrowsTo G)) ⟶ X) : Prop :=
    ∀ x j, IsCocartesianEdge (p ≫ v) (a x j ≫ F)
  obtain ⟨R, hR, hR'⟩ := h.exists_trivialKanFibrations hp (Q := Q') fun F _ ↦
    hsurj.forall (p := fun x ↦ ∀ j, IsCocartesianEdge (p ≫ v) (a x j ≫ F))
  -- the arrows from `G d` to `d` go to equivalences
  have hunit (F : nerve (Collage (arrowsTo G)) ⟶ X) (hF : F ≫ p = r) (hF' : Q' F) (d : C) :
      IsIso (homMk ((nerve.edgeMk ((collageUnit G).app d)).map F)) := by
    obtain ⟨j, g, hg, w⟩ := hG d
    have h₁ : IsIso (homMk
        ((nerve.edgeMk (collageArrow G (f (G.obj d) j))).map F)) := by
      refine (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
        (nonempty_invStruct_of_isCocartesianEdge (p := p ≫ v) _ ?_ ?_)
      · rw [symm_edgeMk_map]
        exact hF' _ j
      · refine (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1
          (HigherToposTheory.isIso_homMk_of_edge_eq ((nerve.edgeMk (f (G.obj d) j)).map v) _ ?_ ?_)
        · apply SSet.yonedaEquiv.symm.injective
          rw [symm_edgeMk_map, ← ha, ← hF]
          rw [Category.assoc, Category.assoc]
          exact (SSet.yonedaEquiv_symm_comp _ _).symm.trans
            (congrArg (· ≫ p ≫ v) (symm_edgeMk_map F _)) |>.symm
        · have : IsIso (f (G.obj d) j) := by
            rw [← IsIso.eq_comp_inv, Category.id_comp] at w
            rw [w]
            infer_instance
          exact isIso_homMk_edgeMk_map v _
    have h₂ := isIso_homMk_edgeMk_map F ((collageRight G).map g)
    obtain ⟨τ⟩ := nonempty_compStruct_map F ((collageArrow_comp_collageRight_map G _ g).trans
      (congrArg (collageArrow G) w))
    have h₃ := @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂
    rwa [homMk_comp_homMk τ] at h₃
  -- restriction to the image of `C` is restriction along `t`
  obtain ⟨k, hk⟩ := exists_nerve_iso_fullSubcategory _ (collageRight_injective G)
  obtain ⟨c', hc'⟩ := exists_overMappingSpace_iso (p := p) k (a := t ≫ r)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ r) hk))
  have hR₁ : (R ≫ c'.hom) ≫ pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint (t ≫ r)) =
      mapsOverInclusion r p Q' ≫ (pre t).app X := by
    refine (Category.assoc _ _ _).trans ((congrArg (R ≫ ·) hc').trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hR).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
    exact (NatTrans.congr_app (pre_map k.hom _) X).symm.trans
      (congrArg (fun l ↦ (pre l).app X) hk)
  have hR₂ : categoricalEquivalences (R ≫ c'.hom) :=
    categoricalEquivalences.comp_mem _ _ (by
      rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hR'
      exact categoricalEquivalence_of_rlp_monomorphisms hR')
      (MorphismProperty.of_isIso _ _)
  refine categoricalEquivalences_restriction_of_retract (i := i) (r := r) (t := t)
    (H := nerveNatTransCylinder (collageUnit G)) (p := p) (Q := Q) (Q' := Q') rfl
    (HigherToposTheory.ι₀_nerveNatTransCylinder _) (HigherToposTheory.ι₁_nerveNatTransCylinder _)
    (nerveNatTransCylinder_collageUnit_comp G) (fun F hF hF' x j ↦ ?_) (fun F hF hF' ↦ ?_)
    (fun F hF hF' d ↦ ?_) hR₁ hR₂ hθ
  · rw [← Category.assoc, ha]
    exact (hQ F hF).1 hF' x j
  · refine (hQ _ ((Category.assoc _ _ _).trans (congrArg (i ≫ ·) hF))).2 fun x j ↦ ?_
    have h₁ := hunit F hF hF' (c x j)
    obtain ⟨τ⟩ := nonempty_compStruct_map F
      ((collageLeft_map_comp_collageArrow G (f x j) (𝟙 _)).trans
        (congrArg (collageArrow G) (Category.comp_id _)))
    have h₂ := isCocartesianEdge_first (q := p ≫ v) (hf := h₁) τ
      ((symm_edgeMk_map F _).symm ▸ hF' x j)
    rwa [symm_edgeMk_map, ← nerveEdge_comp_nerveMap, Category.assoc] at h₂
  · refine HigherToposTheory.isIso_homMk_of_edge_eq _ _ ?_ (hunit F hF hF' (d.obj 0))
    exact (congrArg (F.app (op ⦋1⦌))
      (HigherToposTheory.WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder _ d)).symm

end HigherAlgebra.Quasicategory
