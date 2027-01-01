module

public import HASpec.AppB.S01.I013
import HigherAlgebra.CategoricalPattern.OuterHornMarking
import HigherToposTheory.Chapter3.MarkedPrisms
import HigherToposTheory.Chapter3.SharpRightAnodyne
import all LeanFormalizations.Quasicategories.OneSidedFactorizations
import all HigherAlgebra.MarkedSimplicialSet.PatternLifting
public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open HigherAlgebra HigherAlgebra.MarkedOver
open LeanFormalizations.Quasicategories (leftAnodyneExtensions leftHornInclusions hornSubfamilyHasSmallObjectArgument)
open scoped Simplicial

universe u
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

end

/-- Higher Algebra, Lemma B.1.13. Sharp marking takes left anodyne inclusions to
pattern-anodyne maps over the point with empty diagram family. -/
theorem sharpLeftAnodynePatternAnodyne : HASpec.SharpLeftAnodynePatternAnodyne.{u} := by
  intro G hG X Y f hf
  have h : patternAnodyneGenerators pointEdges.{u} pointTriangles pointDiagrams = G := by
    ext U V i
    refine (patternAnodyneGenerators_iff i).trans (Iff.trans ?_ (hG i).symm)
    exact or_congr .rfl <| or_congr .rfl <| or_congr .rfl <| or_congr .rfl <|
      or_congr (exists_congr fun n ↦ by rw [stdSimplexInitialEdge_eq]; rfl) .rfl
  subst G
  exact (overPoint_anodyne_iff (sharp.map f)).1 (patternAnodyne_sharp_overPoint f hf)

end HABook
