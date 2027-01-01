module

public import HASpec.AppB.S01.I014
import HABook.AppB.S01.I009
import HABook.AppB.S00.I026
import HigherToposTheory.Chapter3.SharpSimplicialCartesianModel
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherAlgebra.CategoricalPattern.OuterHornMarking
import HigherAlgebra.MarkedSimplicialSet.MarkedFibrations
import HigherAlgebra.MarkedSimplicialSet.ProductPattern
import all HigherAlgebra.MarkedSimplicialSet.PatternBaseChange
import HigherToposTheory.Chapter3.MarkedPrisms
import HigherToposTheory.Chapter3.SharpRightAnodyne
import all LeanFormalizations.Quasicategories.OneSidedFactorizations
import all HigherAlgebra.MarkedSimplicialSet.PatternLifting

open CategoryTheory Limits MorphismProperty Opposite MonoidalCategory CartesianMonoidalCategory SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open HigherAlgebra HigherAlgebra.MarkedOver
open LeanFormalizations.Quasicategories (leftAnodyneExtensions leftHornInclusions hornSubfamilyHasSmallObjectArgument)
open scoped Simplicial SSet.modelCategoryQuillen

universe u w
namespace HABook

noncomputable section

private abbrev pointEdges : Set ((Δ[1] : SSet.{u}) ⟶ Δ[0]) := Set.univ
private abbrev pointTriangles : Set ((Δ[2] : SSet.{u}) ⟶ Δ[0]) := Set.univ
private abbrev pointShape : PEmpty.{u + 1} → SSet.{u} := PEmpty.elim
private abbrev pointDiagrams (a : PEmpty.{u + 1}) : simplicialLeftCone (pointShape a) ⟶ Δ[0] :=
  a.elim

private theorem pointPattern : IsCategoricalPattern Δ[0] pointEdges pointTriangles pointShape
    pointDiagrams :=
  ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun a ↦ a.elim⟩

private def overPoint : MarkedSSet.{u} ⥤ MarkedOver pointEdges.{u} where
  obj X := ⟨MarkedSSetOver.mk X (stdSimplex.isTerminalObj₀.from X.obj), fun _ _ ↦ trivial⟩
  map f := ObjectProperty.homMk (Over.homMk f
    (MarkedSSet.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)))
  map_id _ := MarkedOver.hom_ext rfl
  map_comp _ _ := MarkedOver.hom_ext rfl

private def overPointAdjunction : overPoint.{u} ⊣ forgetBase pointEdges.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun f := f.hom.left
          invFun f := ObjectProperty.homMk (Over.homMk f
            (MarkedSSet.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)))
          left_inv _ := MarkedOver.hom_ext rfl
          right_inv _ := rfl } }

private def overPointIso {X Y : MarkedOver pointEdges.{u}} (e : X.obj.left ≅ Y.obj.left) : X ≅ Y :=
  ObjectProperty.isoMk _ (Over.isoMk e
    (MarkedSSet.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)))

private theorem overPoint_anodyne_iff {U V : MarkedSSet.{u}} (j : U ⟶ V) :
    patternAnodyne pointEdges pointTriangles pointDiagrams (overPoint.map j) ↔
      patternAnodyne pointEdges pointTriangles pointDiagrams
        (cell j (stdSimplex.isTerminalObj₀.from V.obj) (fun _ _ ↦ trivial)) :=
  (patternAnodyne pointEdges pointTriangles pointDiagrams).arrow_mk_iso_iff
    (Arrow.isoMk (overPointIso (Iso.refl _)) (overPointIso (Iso.refl _))
      (MarkedOver.hom_ext (by change (𝟙 _) ≫ j.hom = j.hom ≫ 𝟙 _; simp)))

private theorem patternAnodyne_markHorn {n : ℕ} (k : Fin (n + 3)) (hk : k < Fin.last (n + 2)) :
    patternAnodyne pointEdges pointTriangles pointDiagrams
      (overPoint.map (markSubcomplexInl (Λ[n + 2, k] : (Δ[n + 2] : SSet.{u}).Subcomplex))) := by
  let W := patternAnodyne pointEdges.{u} pointTriangles pointDiagrams
  by_cases h : k = 0
  · subst k
    let H := horn.{u} (n + 2) 0
    let V := ofEdges (Δ[n + 2] : SSet.{u}) {stdSimplexInitialEdge (n + 1)}
    obtain ⟨e, he⟩ := HigherAlgebra.exists_horn_initialEdge.{u} n
    let b : V ⟶ markSubcomplex H :=
      ofEdgesLift _ _ (𝟙 _) (by
        intro edge hedge
        rw [Set.mem_singleton_iff] at hedge
        subst edge
        exact Or.inl ⟨e, he.trans (Category.comp_id _).symm⟩)
    have po : IsPushout (V.comapHom H.ι)
        (⟨𝟙 _, fun _ ↦ trivial⟩ : V.comap H.ι ⟶ sharp.obj (H : SSet.{u}))
        b (markSubcomplexInl H) :=
      isPushout_of_isPushout_hom
        (show IsPushout H.ι (𝟙 _) (𝟙 _) H.ι from IsPushout.id_vert _)
        (by
          rintro edge (⟨e', rfl⟩ | ⟨x, rfl⟩)
          · exact Or.inr (Or.inl ⟨e', trivial, rfl⟩)
          · exact Or.inr (Or.inr ⟨x, rfl⟩))
    let := overPointAdjunction.isLeftAdjoint
    exact W.of_isPushout (po.flip.map overPoint) ((overPoint_anodyne_iff _).2
      (patternAnodyneGenerators_le _ (.outerHorn n _ trivial _)))
  · have hk₀ : 0 < k := Fin.pos_iff_ne_zero.2 h
    let := overPointAdjunction.isLeftAdjoint
    exact W.of_isPushout ((isPushout_markSubcomplex (horn (n + 2) k)).map overPoint)
      ((overPoint_anodyne_iff _).2 (patternAnodyneGenerators_le _ (.innerHorn _ k hk₀ hk _ _)))

private theorem sharpHorn_comp_marking {n : ℕ} (k : Fin (n + 1)) :
    sharp.map (Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex).ι =
      markSubcomplexInl Λ[n, k] ≫ markSubcomplexToSharp Λ[n, k] :=
  MarkedSSet.hom_ext (Category.comp_id _).symm

private theorem patternAnodyne_sharpHorn {n : ℕ} (k : Fin (n + 2)) (hk : k < Fin.last (n + 1)) :
    patternAnodyne pointEdges pointTriangles pointDiagrams
      (overPoint.map (sharp.map (horn.{u} (n + 1) k).ι)) := by
  let W := patternAnodyne pointEdges.{u} pointTriangles pointDiagrams
  rcases n with _ | _ | n
  · have hk₀ : k = 0 := Fin.ext (by simpa using hk)
    subst k
    let a := horn.ι (0 : Fin 2) 1 (by decide)
    have hface : horn.{u} 1 0 = stdSimplex.face {(1 : Fin 2)}ᶜ := by
      refine le_antisymm ?_ (face_le_horn 1 0 (by decide))
      rw [horn_eq_iSup]
      apply iSup_le
      rintro ⟨j, hj⟩
      fin_cases j
      · exact (hj rfl).elim
      · exact le_rfl
    have ha : IsIso a := by
      have hf : IsIso (horn.faceι.{u} (0 : Fin 2) 1 (by decide)) := by
        refine ⟨⟨Subcomplex.homOfLE hface.le, ?_, ?_⟩⟩
        · apply (cancel_mono (stdSimplex.face.{u} {(1 : Fin 2)}ᶜ).ι).1
          simp [horn.faceι]
        · apply (cancel_mono (horn.{u} 1 0).ι).1
          simp [horn.faceι]
      have he : (stdSimplex.faceSingletonComplIso.{u} (1 : Fin 2)).inv ≫ a =
          horn.faceι (0 : Fin 2) 1 (by decide) := horn.faceSingletonComplIso_inv_ι _ _ _
      have : IsIso ((stdSimplex.faceSingletonComplIso.{u} (1 : Fin 2)).inv ≫ a) :=
        he.symm ▸ hf
      exact IsIso.of_isIso_comp_left (stdSimplex.faceSingletonComplIso.{u} (1 : Fin 2)).inv a
    apply (W.arrow_mk_iso_iff
      (Arrow.isoMk (overPoint.mapIso (sharp.mapIso (asIso a))) (Iso.refl _) ?_)).1
    · exact (overPoint_anodyne_iff _).2 (patternAnodyneGenerators_le _ (.edge _ _))
    · apply MarkedOver.hom_ext
      change a ≫ (horn 1 0).ι = stdSimplex.δ (1 : Fin 2) ≫ 𝟙 _
      rw [Category.comp_id]
      exact horn.ι_ι 0 1 (by decide)
  · rw [sharpHorn_comp_marking, Functor.map_comp]
    refine W.comp_mem _ _ (patternAnodyne_markHorn k hk) ?_
    apply (overPoint_anodyne_iff _).2
    fin_cases k
    · exact patternAnodyne_markSubcomplexToSharp_horn_two_zero pointPattern _ trivial
        (fun _ ↦ trivial)
    · exact patternAnodyneGenerators_le _ (.triangle _ trivial _)
    · exact (lt_irrefl _ hk).elim
  · rw [sharpHorn_comp_marking, Functor.map_comp]
    refine W.comp_mem _ _ (patternAnodyne_markHorn k hk) ?_
    let H := horn.{u} (n + 3) k
    let inv : sharp.obj (Δ[n + 3] : SSet.{u}) ⟶ markSubcomplex H :=
      ⟨𝟙 _, fun {e} _ ↦ Or.inl ⟨SSet.yonedaEquiv.symm
        ⟨SSet.yonedaEquiv e, by rw [horn_obj_eq_univ k 1]; exact Set.mem_univ _⟩, by
          change SSet.yonedaEquiv.symm _ ≫ H.ι = e ≫ 𝟙 _
          rw [SSet.yonedaEquiv_symm_comp, Category.comp_id]
          exact SSet.yonedaEquiv.symm_apply_apply _⟩⟩
    let e : markSubcomplex H ≅ sharp.obj (Δ[n + 3] : SSet.{u}) :=
      ⟨markSubcomplexToSharp H, inv, MarkedSSet.hom_ext (Category.id_comp _),
        MarkedSSet.hom_ext (Category.id_comp _)⟩
    change W (overPoint.mapIso e).hom
    exact W.of_isIso _

/-- HA B.1.13, used for the left-anodyne factor of the pushout-product in B.1.14. -/
private theorem patternAnodyne_sharp_overPoint {U V : SSet.{u}} (j : U ⟶ V)
    (hj : leftAnodyneExtensions j) :
    patternAnodyne pointEdges pointTriangles pointDiagrams (overPoint.map (sharp.map j)) := by
  let W := patternAnodyne pointEdges.{u} pointTriangles pointDiagrams
  have : IsWeaklySaturated.{u} (W.inverseImage (sharp ⋙ overPoint)) :=
    isWeaklySaturated_inverseImage (sharpCoreAdjunction.comp overPointAdjunction) W
  have : HasSmallObjectArgument.{u} leftHornInclusions.{u} :=
    hornSubfamilyHasSmallObjectArgument _ (fun _ _ _ ⟨i, _⟩ ↦
      SSet.modelCategoryQuillen.horn_ι_mem_J _ i)
  have h : weakSaturation.{u} leftHornInclusions.{u} j := by
    rw [weakSaturation_eq_llp_rlp]
    exact hj
  apply weakSaturation_le (W := W.inverseImage (sharp ⋙ overPoint)) _ _ h
  rintro _ _ _ @⟨n, k, hk⟩
  exact patternAnodyne_sharpHorn k hk

section ProductWithPoint

variable {S : SSet.{u}} {M : Set ((Δ[1] : SSet.{u}) ⟶ S)}
  {T : Set ((Δ[2] : SSet.{u}) ⟶ S)} {A : Type w} {K : A → SSet.{u}}
  {p : ∀ a, simplicialLeftCone (K a) ⟶ S}

private abbrev pointProductEdges := prodSimplices pointEdges.{u} M
private abbrev pointProductTriangles := prodSimplices pointTriangles.{u} T
private abbrev pointProductDiagrams := prodPatternDiagram pointDiagrams.{u} p

private abbrev markedBase (M : Set ((Δ[1] : SSet.{u}) ⟶ S))
    (hM : ∀ x : S _⦋0⦌, SSet.const x ∈ M) : MarkedSSet.{u} := ⟨S, M, hM⟩

private def pointProjection (hp : IsCategoricalPattern S M T K p) :
    markedBase pointProductEdges ((pointPattern.prod hp).const_mem) ⟶ markedBase M hp.const_mem :=
  ⟨prod.snd, fun h ↦ h.2⟩

private def projectPoint (hp : IsCategoricalPattern S M T K p) :
    MarkedOver (pointProductEdges (M := M)) ⥤ MarkedOver M :=
  (toOver (markedBase (S := Δ[0] ⨯ S) (pointProductEdges (M := M))
    ((pointPattern.prod hp).const_mem)) ⋙ Over.map (pointProjection hp)) ⋙
      fromOver (markedBase M hp.const_mem)

private def projectPointAdjunction (hp : IsCategoricalPattern S M T K p) :
    projectPoint hp ⊣
      ((toOver (markedBase M hp.const_mem) ⋙ Over.pullback (pointProjection hp)) ⋙
        fromOver (markedBase (S := Δ[0] ⨯ S) (pointProductEdges (M := M))
          ((pointPattern.prod hp).const_mem))) :=
  ((overEquiv _).toAdjunction.comp (Over.mapPullbackAdj (pointProjection hp))).comp
    (overEquiv _).symm.toAdjunction

private def cellArrowIso {X Y : MarkedOver M} (f : X ⟶ Y) {U V : MarkedSSet.{u}}
    {j : U ⟶ V} {b : V.obj ⟶ S} (hb : ∀ e ∈ V.marked, e ≫ b ∈ M)
    (e : Arrow.mk f.hom.left ≅ Arrow.mk j)
    (h : e.hom.right.hom ≫ b = Y.obj.hom.hom) :
    Arrow.mk f ≅ Arrow.mk (cell j b hb) := by
  have hw : e.hom.left.hom ≫ j.hom = f.hom.left.hom ≫ e.hom.right.hom :=
    congrArg MarkedSSet.Hom.hom e.hom.w
  have hx : e.hom.left.hom ≫ (j.hom ≫ b) = X.obj.hom.hom := by
    rw [← Category.assoc, hw, Category.assoc, h]
    exact congrArg MarkedSSet.Hom.hom (Over.w f.hom)
  exact Arrow.isoMk
    (ObjectProperty.isoMk _ (Over.isoMk (Arrow.leftFunc.mapIso e) (MarkedSSet.hom_ext hx)))
    (ObjectProperty.isoMk _ (Over.isoMk (Arrow.rightFunc.mapIso e) (MarkedSSet.hom_ext h)))
    (MarkedOver.hom_ext hw)

private theorem projectPoint_cell_anodyne (hp : IsCategoricalPattern S M T K p)
    {U V : MarkedSSet.{u}} (j : U ⟶ V) (b : V.obj ⟶ Δ[0] ⨯ S)
    (hb : ∀ e ∈ V.marked, e ≫ b ∈ pointProductEdges (M := M))
    (h : patternAnodyne M T p (cell j (b ≫ prod.snd) (fun e he ↦
      Category.assoc e b prod.snd ▸ (hb e he).2))) :
    patternAnodyne M T p ((projectPoint hp).map (cell j b hb)) := by
  refine ((patternAnodyne M T p).arrow_mk_iso_iff
    (cellArrowIso ((projectPoint hp).map (cell j b hb)) (j := j) (b := b ≫ prod.snd)
      _ (Iso.refl (Arrow.mk j)) ?_)).2 h
  exact Category.id_comp _

/-- The projection from the product with the point carries each of the seven
generator families to the same family over the original pattern. -/
private theorem patternAnodyne_projectPoint (hp : IsCategoricalPattern S M T K p)
    {X Y : MarkedOver (pointProductEdges (M := M))} (f : X ⟶ Y)
    (hf : patternAnodyne pointProductEdges (pointProductTriangles (T := T)) (pointProductDiagrams (p := p)) f) :
    patternAnodyne M T p ((projectPoint hp).map f) := by
  let W := patternAnodyne M T p
  let F := projectPoint hp
  have : IsWeaklySaturated.{u} (W.inverseImage F) :=
    isWeaklySaturated_inverseImage (projectPointAdjunction hp) W
  change (W.inverseImage F) f
  refine weakSaturation_le (W := W.inverseImage F) ?_ f hf
  intro X Y g hg
  rcases hg with ⟨b, ht, hb⟩ | ⟨b, ht, hb⟩ | ⟨b, hb⟩ | ⟨a, hb⟩ |
    ⟨n, b, ht, hb⟩ | ⟨n, k, hk, hn, b, hb⟩ | ⟨n, a, b, h, hb⟩
  · exact projectPoint_cell_anodyne hp _ _ hb (patternAnodyneGenerators_le _ (.triangle _ ht.2 _))
  · refine projectPoint_cell_anodyne hp _ _ hb (patternAnodyneGenerators_le _ (.tetrahedron _ ?_ _))
    intro σ
    rw [← Category.assoc]
    exact (ht σ).2
  · exact projectPoint_cell_anodyne hp _ _ hb (patternAnodyneGenerators_le _ (.edge _ _))
  · rcases a with ⟨a, _⟩ | ⟨x, a⟩
    · exact a.elim
    · apply projectPoint_cell_anodyne hp _ _ hb
      have he : pointProductDiagrams (p := p) (.inr (x, a)) ≫ prod.snd = p a :=
        prod.lift_snd _ _
      have aux (b' : simplicialLeftCone (K a) ⟶ S) (hmark) (hEq : b' = p a) :
          patternAnodyne M T p (cell (sharp.map (simplicialLeftConeDiagram.app (K a))) b' hmark) := by
        subst b'
        exact patternAnodyneGenerators_le _ (.cone a _)
      exact aux _ _ he
  · refine projectPoint_cell_anodyne hp _ _ hb (patternAnodyneGenerators_le _ (.outerHorn n _ ?_ _))
    rw [← Category.assoc]
    exact ht.2
  · exact projectPoint_cell_anodyne hp _ _ hb (patternAnodyneGenerators_le _ (.innerHorn n k hk hn _ _))
  · rcases a with ⟨a, _⟩ | ⟨x, a⟩
    · exact a.elim
    · refine projectPoint_cell_anodyne hp _ _ hb (patternAnodyneGenerators_le _ (.join n a _ ?_ _))
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun t ↦ t ≫ prod.snd) h).trans (prod.lift_snd _ _))

end ProductWithPoint

section Restriction

variable {S : SSet.{u}} {M : Set ((Δ[1] : SSet.{u}) ⟶ S)}
  {T : Set ((Δ[2] : SSet.{u}) ⟶ S)} {A : Type w} {K : A → SSet.{u}}
  {p : ∀ a, simplicialLeftCone (K a) ⟶ S}

private abbrev specGenerators (M : Set ((Δ[1] : SSet.{u}) ⟶ S))
    (T : Set ((Δ[2] : SSet.{u}) ⟶ S)) (p : ∀ a, simplicialLeftCone (K a) ⟶ S) :
    MorphismProperty (MarkedOver M) :=
  fun _ _ i ↦
    let liesOver {U V : MarkedSSet.{u}} (j : U ⟶ V) (b : V.obj ⟶ S) :=
      Arrow.mk i.hom = Arrow.mk (sliceCell j b)
    (∃ b ∈ T, (∀ e, e ≫ b ∈ M) ∧ liesOver (markSubcomplexToSharp Λ[2, 1]) b) ∨
    (∃ b : collapsedTetrahedron ⟶ S, (∀ e, e ≫ b ∈ M) ∧ (∀ σ, σ ≫ b ∈ T) ∧
      liesOver (flatToSharp.app collapsedTetrahedron) b) ∨
    (∃ b ∈ M, liesOver (sharp.map (stdSimplex.δ (1 : Fin 2))) b) ∨
    (∃ a, liesOver (sharp.map (simplicialLeftConeDiagram.app (K a))) (p a)) ∨
    (∃ (n : ℕ) (b : Δ[n + 2] ⟶ S), stdSimplexInitialEdge (n + 1) ≫ b ∈ M ∧
      stdSimplexOuterTriangle n ≫ b ∈ T ∧
      liesOver ((ofEdges Δ[n + 2] {stdSimplexInitialEdge (n + 1)}).comapHom Λ[n + 2, 0].ι) b) ∨
    (∃ (n : ℕ) (k : Fin (n + 1)) (b : Δ[n] ⟶ S), 0 < k ∧ k < Fin.last n ∧
      liesOver (flat.map Λ[n, k].ι) b) ∨
    ∃ (n : ℕ) (a : A) (b : simplicialJoin Δ[n + 1] (K a) ⟶ S),
      lastVertexCone (n + 1) (K a) ≫ b = p a ∧
      liesOver ((ofEdges _ (Set.range fun e : Δ[1] ⟶ simplicialLeftCone (K a) ↦
        e ≫ lastVertexCone (n + 1) (K a))).comapHom
          ((simplicialJoinFixedRight (K a)).map ∂Δ[n + 1].ι)) b

private theorem patternAnodyne_eq_spec :
    patternAnodyne M T p = weakSaturation.{u} (specGenerators M T p) := by
  unfold patternAnodyne
  congr 1
  ext _ _ i
  exact patternAnodyneGenerators_iff i

private theorem fibered_isLocal (hp : IsCategoricalPattern S M T K p)
    [HasTerminal (MarkedOver M)] (Z : MarkedOver M)
    (hZ : HASpec.PatternFibrations.IsFibered M T p Z.obj) :
    HigherAlgebra.SimplicialCategory.IsLocal (patternAnodyne M T p) Z := by
  have he := (HABook.fiberedObjectsByLimits S M T A K p hp Z.obj Z.property hZ.1).2 hZ.2.2
  exact (isLocal_patternAnodyne_iff_hasCocartesianMarking hp Z).2
    ⟨hZ.1, hZ.2.2, he.1.1 hZ.2.1⟩

private theorem sharpTensor_marked_mem {Y : MarkedOver M} (L : SSet.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ (sharp.obj L ⊗ Y.obj.left).obj)
    (he : e ∈ (sharp.obj L ⊗ Y.obj.left).marked) :
    e ≫ (((sharpTensorBifunctor S).obj L).obj Y.obj).hom.hom ∈ M := by
  rw [sharpTensor_obj_hom]
  change e ≫ (snd (sharp.obj L) Y.obj.left).hom ≫ Y.obj.hom.hom ∈ M
  rw [← Category.assoc]
  exact Y.property _ he.2

private abbrev sharpTensorCorner {X Y : MarkedOver M} (f : X ⟶ Y) {U V : SSet.{u}} (j : U ⟶ V) :
    MarkedOver M :=
  ⟨(sharpTensorPushoutProduct j f.hom).pt, fun e he ↦ by
    rw [← congrArg MarkedSSet.Hom.hom (Over.w (sharpTensorPushoutProduct j f.hom).ι),
      MarkedSSet.comp_hom, ← Category.assoc]
    exact sharpTensor_marked_mem V _ ((sharpTensorPushoutProduct j f.hom).ι.left.map_mem he)⟩

private abbrev sharpTensorCornerMap {X Y : MarkedOver M} (f : X ⟶ Y) {U V : SSet.{u}} (j : U ⟶ V) :
    sharpTensorCorner f j ⟶ ⟨((sharpTensorBifunctor S).obj V).obj Y.obj, sharpTensor_marked_mem V⟩ :=
  ObjectProperty.homMk (sharpTensorPushoutProduct j f.hom).ι

/-- HA B.1.9, instantiated on the exact pushout-product that represents a lifting problem
against restriction of sharp mapping spaces. -/
private theorem patternAnodyne_sharpTensorPushoutProduct
    (hpush : HASpec.PatternPushoutProductAnodyne.{u, u, w})
    (hp : IsCategoricalPattern S M T K p) {X Y : MarkedOver M}
    (f : X ⟶ Y) (hf : Mono f.hom.left.hom) {U V : SSet.{u}} (j : U ⟶ V) (hj : Mono j)
    (h : patternAnodyne pointEdges pointTriangles pointDiagrams (overPoint.map (sharp.map j)) ∨
      patternAnodyne M T p f) :
    patternAnodyne M T p (sharpTensorCornerMap f j) := by
  let q := sharpTensorCornerMap f j
  let g := overPoint.map (sharp.map j)
  let i := (Arrow.mk (sharp.map j) □ Arrow.mk f.hom.left).hom
  let b := prod.lift ((fst (sharp.obj V) Y.obj.left).hom ≫ stdSimplex.isTerminalObj₀.from V)
    ((snd (sharp.obj V) Y.obj.left).hom ≫ Y.obj.hom.hom)
  have hb (e) (he : e ∈ (sharp.obj V ⊗ Y.obj.left).marked) :
      e ≫ b ∈ pointProductEdges (M := M) :=
    (comp_lift_mem_prodSimplices_iff _ _ _).2 ⟨trivial, by
      rw [← Category.assoc]
      exact Y.property _ he.2⟩
  have hprod := hpush Δ[0] S pointEdges pointTriangles PEmpty pointShape pointDiagrams
    M T A K p pointPattern hp g f hj hf
  change (weakSaturation.{u} (specGenerators pointEdges pointTriangles pointDiagrams) g ∨
    weakSaturation.{u} (specGenerators M T p) f) →
      weakSaturation.{u} (specGenerators pointProductEdges (pointProductTriangles (T := T))
        (pointProductDiagrams (p := p))) (cell i b hb) at hprod
  simp only [← patternAnodyne_eq_spec] at hprod
  have hproj := patternAnodyne_projectPoint hp _ (hprod h)
  have hcell : patternAnodyne M T p (cell i (b ≫ prod.snd)
      (fun e he ↦ Category.assoc e b prod.snd ▸ (hb e he).2)) := by
    exact ((patternAnodyne M T p).arrow_mk_iso_iff
      (cellArrowIso ((projectPoint hp).map (cell i b hb)) _ (Iso.refl (Arrow.mk i))
        (Category.id_comp _))).1 hproj
  let e : Arrow.mk q.hom.left ≅ Arrow.mk i :=
    pushoutObjObjιIso (exteriorPushoutProductForget (sharpOverPointMap j) f.hom)
  refine ((patternAnodyne M T p).arrow_mk_iso_iff (cellArrowIso q _ e ?_)).2 hcell
  change (𝟙 _) ≫ (b ≫ prod.snd) = _
  rw [Category.id_comp, prod.lift_snd, sharpTensor_obj_hom]
  rfl

private theorem hasLiftingProperty_sharpMapOverPrecomp
    (hpush : HASpec.PatternPushoutProductAnodyne.{u, u, w})
    (hp : IsCategoricalPattern S M T K p) {X Y Z : MarkedOver M}
    (f : X ⟶ Y) (hf : Mono f.hom.left.hom) (hZ : HASpec.PatternFibrations.IsFibered M T p Z.obj)
    {U V : SSet.{u}} (j : U ⟶ V) (hj : Mono j)
    (h : leftAnodyneExtensions j ∨ patternAnodyne M T p f) :
    HasLiftingProperty j (sharpMapOverPrecomp f.hom Z.obj) := by
  have := hasTerminal_markedOver hp.const_mem
  have hlocal := fibered_isLocal hp Z hZ
  let P := sharpTensorPushoutProduct j f.hom
  let i := sharpTensorCornerMap f j
  have hi := patternAnodyne_sharpTensorPushoutProduct hpush hp f hf j hj
    (h.imp (patternAnodyne_sharp_overPoint j) id)
  refine ⟨fun {a b} sq ↦ ?_⟩
  let a' := sharpTensorHomEquiv U Y.obj Z.obj a
  let b' := sharpTensorHomEquiv V X.obj Z.obj b
  have w : ((sharpTensorBifunctor S).map j).app X.obj ≫ b' =
      ((sharpTensorBifunctor S).obj U).map f.hom ≫ a' :=
    (sharpTensorHomEquiv_comp_parameter j X.obj Z.obj b).symm.trans
      ((congrArg (sharpTensorHomEquiv U X.obj Z.obj) sq.w.symm).trans
        (sharpTensorHomEquiv_comp_precomp U f.hom Z.obj a))
  let a₀ : sharpTensorCorner f j ⟶ Z := ObjectProperty.homMk (P.isPushout.desc b' a' w)
  have sq₀ : CommSq a₀ i (terminal.from Z) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := (hlocal _ hi).sq_hasLift sq₀ |>.exists_lift
  have hfac : P.ι ≫ l.l.hom = P.isPushout.desc b' a' w := congrArg (·.hom) l.fac_left
  refine ⟨⟨⟨(sharpTensorHomEquiv V Y.obj Z.obj).symm l.l.hom, ?_, ?_⟩⟩⟩
  · apply (sharpTensorHomEquiv U Y.obj Z.obj).injective
    rw [sharpTensorHomEquiv_comp_parameter, Equiv.apply_symm_apply,
      ← P.inr_ι, Category.assoc, hfac, P.isPushout.inr_desc]
  · apply (sharpTensorHomEquiv V X.obj Z.obj).injective
    rw [sharpTensorHomEquiv_comp_precomp, Equiv.apply_symm_apply,
      ← P.inl_ι, Category.assoc, hfac, P.isPushout.inl_desc]

private theorem leftFibration_sharpMapOverPrecomp
    (hpush : HASpec.PatternPushoutProductAnodyne.{u, u, w})
    (hp : IsCategoricalPattern S M T K p) {X Y Z : MarkedOver M}
    (f : X ⟶ Y) (hf : Mono f.hom.left.hom) (hZ : HASpec.PatternFibrations.IsFibered M T p Z.obj) :
    IsLeftFibration (sharpMapOverPrecomp f.hom Z.obj) := by
  intro n k hk
  exact hasLiftingProperty_sharpMapOverPrecomp hpush hp f hf hZ _ inferInstance
    (.inl (le_llp_rlp leftHornInclusions _ (.intro k hk)))

private theorem trivialKanFibrations_sharpMapOverPrecomp
    (hpush : HASpec.PatternPushoutProductAnodyne.{u, u, w})
    (hp : IsCategoricalPattern S M T K p) {X Y Z : MarkedOver M}
    (f : X ⟶ Y) (hf : Mono f.hom.left.hom) (hZ : HASpec.PatternFibrations.IsFibered M T p Z.obj)
    (ha : patternAnodyne M T p f) :
    trivialKanFibrations (sharpMapOverPrecomp f.hom Z.obj) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact fun _ _ j hj ↦ hasLiftingProperty_sharpMapOverPrecomp hpush hp f hf hZ j hj (.inr ha)

/-- The empty-source restriction is a left fibration with terminal codomain. -/
private theorem kanComplex_sharpMapOver
    (hpush : HASpec.PatternPushoutProductAnodyne.{u, u, w})
    (hp : IsCategoricalPattern S M T K p) (X : MarkedOver M) {Z : MarkedOver M}
    (hZ : HASpec.PatternFibrations.IsFibered M T p Z.obj) :
    (sharpMapOver X.obj Z.obj : SSet.{u}).KanComplex := by
  have := MarkedOver.isLocallyPresentable hp.const_mem
  have := (restrictMarkingAdjunction hp.const_mem).isLeftAdjoint
  let I : MarkedOver M := ⊥_ (MarkedOver M)
  have hi : IsInitial I.obj := initialIsInitial.isInitialObj (markedEdgesIn M).ι
  have hInitial (U : SSet.{u}) : IsInitial (((sharpTensorBifunctor S).obj U).obj I.obj) := by
    have := sharpTensor_preservesColimits_slice S U
    exact hi.isInitialObj ((sharpTensorBifunctor S).obj U)
  have ht : IsTerminal (sharpMapOver I.obj Z.obj : SSet.{u}) :=
    IsTerminal.ofUniqueHom
      (fun U ↦ (sharpTensorHomEquiv U I.obj Z.obj).symm ((hInitial U).to Z.obj))
      (fun U _ ↦ (sharpTensorHomEquiv U I.obj Z.obj).injective ((hInitial U).hom_ext _ _))
  let f : I ⟶ X := initial.to X
  have hq := leftFibration_sharpMapOverPrecomp hpush hp f (cofibrations_initial hp.const_mem X) hZ
  refine (isLeftFibration_terminal_iff_kanComplex _).1 (fun n k hk ↦ ?_)
  exact (HasLiftingProperty.iff_of_arrow_iso_right _
    (Arrow.isoMk (f := Arrow.mk (sharpMapOverPrecomp f.hom Z.obj))
      (g := Arrow.mk (terminal.from (sharpMapOver X.obj Z.obj : SSet.{u})))
      (Iso.refl _) (ht.uniqueUpToIso terminalIsTerminal) (terminalIsTerminal.hom_ext _ _))).1
    (hq n k hk)

end Restriction

/-- Higher Algebra B.1.14. Restriction into a fibered object is a Kan fibration
between Kan complexes, trivial for a pattern-anodyne map. -/
public theorem categoricalPatternMappingFibration :
    HASpec.categoricalPatternMappingFibration.{u, w} := by
  suffices assemble : HASpec.PatternPushoutProductAnodyne.{u, u, w} →
      HASpec.categoricalPatternMappingFibration.{u, w} from
    assemble patternPushoutProductAnodyne.{u, u, w}
  intro hpush
  unfold HASpec.categoricalPatternMappingFibration
  intro S M T A K p hp _ _ _ _ _ _ _ _ _ G X Y f hf Z hZ q
  have hp' : IsCategoricalPattern S M T K p := hp
  have hf' : Mono f.hom.left.hom := (MarkedSSet.cofibrations_iff _).1 hf
  have hG : G = patternAnodyneGenerators M T p := by
    ext _ _ i
    exact ((patternAnodyneGenerators_iff i).trans <|
      or_congr .rfl <| or_congr .rfl <| or_congr .rfl <| or_congr .rfl <|
        or_congr (exists_congr fun n ↦ by rw [stdSimplexInitialEdge_eq]; rfl) .rfl).symm
  have hY := kanComplex_sharpMapOver hpush hp' Y hZ
  let := kanComplex_sharpMapOver hpush hp' X hZ
  refine ⟨fibration_of_isLeftFibration_of_kanComplex q
    (leftFibration_sharpMapOverPrecomp hpush hp' f hf' hZ), hY, inferInstance, ?_⟩
  rw [hG]
  exact trivialKanFibrations_sharpMapOverPrecomp hpush hp' f hf' hZ

end
end HABook
