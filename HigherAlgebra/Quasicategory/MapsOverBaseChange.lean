module

public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter3.CartesianExponentials

/-!
# Maps over a base and base change

Let `t : Z ⟶ T` be the pullback of `p : X ⟶ S` along `b : T ⟶ S`. The maps from `a : A ⟶ T` to `Z`
over `T` are the same as the maps from `A` to `X` over `S`. This holds for the simplicial sets of
maps (`exists_overMappingSpace_iso_of_isPullback`), for the fibers of `t` and `p`, which are the maps
from a point (`exists_fiber_iso_of_isPullback`), and for full simplicial subsets that correspond
to each other (`exists_mapsOverSubcomplex_iso_of_isPullback`).

If `A` is a point, then the maps from `A` to `X` over `S` are the fiber of `p` over the image of the
point (`exists_overMappingSpace_iso_fiber`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (evalAtVertex overMappingSpace)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint
  uncurry_functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A S T X Z : SSet.{u}} {k : Z ⟶ X} {t : Z ⟶ T} {p : X ⟶ S} {b : T ⟶ S}

/-- Let `t` be the pullback of `p` along `b`. The fibers of `t` are isomorphic to fibers of `p`. -/
theorem exists_fiber_iso_of_isPullback (sq : IsPullback k t p b) {x : T _⦋0⦌} {s : S _⦋0⦌}
    (hs : b.app (op ⦋0⦌) x = s) :
    ∃ e : pullback t (SSet.const x : (Δ[0] : SSet.{u}) ⟶ T) ≅
        pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S),
      e.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ k := by
  subst hs
  have h := (IsPullback.of_hasPullback t (SSet.const x : (Δ[0] : SSet.{u}) ⟶ T)).flip.paste_vert
    sq.flip
  rw [SSet.const_comp] at h
  exact ⟨h.flip.isoPullback, h.flip.isoPullback_hom_fst⟩

/-- Let `t` be the pullback of `p` along `b`. The simplicial set of maps to `Z` over `T` is
isomorphic to the simplicial set of maps to `X` over `S`. -/
theorem exists_overMappingSpace_iso_of_isPullback (sq : IsPullback k t p b) {a : A ⟶ T} {a' : A ⟶ S}
    (h : a ≫ b = a') :
    ∃ e : overMappingSpace (Over.mk a) (Over.mk t) ≅ overMappingSpace (Over.mk a') (Over.mk p),
      e.hom ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a') =
        pullback.fst ((ihom A).map t) (functionSpaceDiagramPoint a) ≫ (ihom A).map k := by
  subst h
  have h := (IsPullback.of_hasPullback ((ihom A).map t) (functionSpaceDiagramPoint a)).flip
    |>.paste_vert (sq.map (ihom A)).flip
  rw [functionSpaceDiagramPoint_comp_map] at h
  exact ⟨h.flip.isoPullback, h.flip.isoPullback_hom_fst⟩

/-- The vertices of a simplicial set of maps over `a` are maps over `a`. -/
private theorem symm_app_comp_eq {K : SSet.{u}} {a : A ⟶ T} {G : K ⟶ (ihom A).obj Z}
    (hG : G ≫ (ihom A).map t = stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint a)
    (x : K _⦋0⦌) : (functionSpaceVertexEquiv A Z).symm (G.app (op ⦋0⦌) x) ≫ t = a := by
  apply (functionSpaceVertexEquiv A T).injective
  rw [← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
  have h := congrArg ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) ≫ ·) hG
  rw [← Category.assoc _ (stdSimplex.isTerminalObj₀.from K),
    stdSimplex.isTerminalObj₀.hom_ext (SSet.const x ≫ _) (𝟙 _), Category.id_comp,
    SSet.const_comp] at h
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_const] at h'
  exact h'.trans (SSet.yonedaEquiv.apply_symm_apply _)

/-- Let `t` be the pullback of `p` along `b`. The full simplicial subset of the maps to `Z` over `T`
with a property `Q` is isomorphic to the full simplicial subset of the maps to `X` over `S` with a
property `Q'`, if these properties correspond to each other. -/
theorem exists_mapsOverSubcomplex_iso_of_isPullback (sq : IsPullback k t p b) {a : A ⟶ T}
    {a' : A ⟶ S} (h : a ≫ b = a') {Q : (A ⟶ Z) → Prop} {Q' : (A ⟶ X) → Prop}
    (hQ : ∀ F, F ≫ t = a → (Q F ↔ Q' (F ≫ k))) :
    ∃ e : (mapsOverSubcomplex a t Q : SSet.{u}) ≅ (mapsOverSubcomplex a' p Q' : SSet.{u}),
      e.hom ≫ mapsOverInclusion a' p Q' = mapsOverInclusion a t Q ≫ (ihom A).map k := by
  obtain ⟨c, hc⟩ := exists_overMappingSpace_iso_of_isPullback sq h
  subst h
  have hk {K : SSet.{u}} (G : K ⟶ (ihom A).obj Z) (x : K _⦋0⦌) :
      (functionSpaceVertexEquiv A X).symm ((G ≫ (ihom A).map k).app (op ⦋0⦌) x) =
        (functionSpaceVertexEquiv A Z).symm (G.app (op ⦋0⦌) x) ≫ k := by
    rw [Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
    rfl
  let i := (mapsOverSubcomplex a t Q).ι
  let i' := (mapsOverSubcomplex (a ≫ b) p Q').ι
  let g : (mapsOverSubcomplex (a ≫ b) p Q' : SSet.{u}) ⟶ (ihom A).obj Z :=
    i' ≫ c.inv ≫ pullback.fst ((ihom A).map t) (functionSpaceDiagramPoint a)
  have hg : g ≫ (ihom A).map k = mapsOverInclusion (a ≫ b) p Q' := by
    simp only [g, Category.assoc]
    rw [← hc, Iso.inv_hom_id_assoc]
    rfl
  have hgt : g ≫ (ihom A).map t =
      stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint a := by
    simp only [g, Category.assoc]
    rw [pullback.condition]
    simp only [← Category.assoc]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨d, hd⟩ := exists_comp_mapsOverInclusion (a := a ≫ b) (p := p) (Q := Q')
    (mapsOverInclusion a t Q ≫ (ihom A).map k)
    (by rw [Category.assoc, ← Functor.map_comp, sq.w, Functor.map_comp,
      mapsOverInclusion_comp_map_assoc, functionSpaceDiagramPoint_comp_map])
    fun x ↦ by
      rw [hk]
      exact (hQ _ (symm_app_comp_eq (mapsOverInclusion_comp_map a t Q) x)).1
        (prop_of_mapsOverSubcomplex x)
  obtain ⟨d', hd'⟩ := exists_comp_mapsOverInclusion (a := a) (p := t) (Q := Q) g hgt fun x ↦ by
    refine (hQ _ (symm_app_comp_eq hgt x)).2 ?_
    rw [← hk, hg]
    exact prop_of_mapsOverSubcomplex x
  have hdi : d ≫ i' = i ≫ c.hom := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine (Category.assoc _ _ _).trans (hd.trans (Eq.symm ?_))
    exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) hc).trans (Category.assoc _ _ _).symm)
  refine ⟨⟨d, d', ?_, ?_⟩, hd⟩
  · rw [← cancel_mono (mapsOverInclusion a t Q), Category.assoc, hd', Category.id_comp]
    simp only [g]
    rw [reassoc_of% hdi, Iso.hom_inv_id_assoc]
    rfl
  · rw [← cancel_mono (mapsOverInclusion (a ≫ b) p Q'), Category.assoc, hd, reassoc_of% hd', hg,
      Category.id_comp]

/-- Let `A` be a subobject of the point with a vertex `v`. The simplicial set of maps from `A` to
`X` over `S` is isomorphic to the fiber of `p` over the image of `v`. -/
theorem exists_overMappingSpace_iso_fiber (hA : ∀ (K : SSet.{u}) (f g : K ⟶ A), f = g)
    (v : A _⦋0⦌) (a : A ⟶ S) (p : X ⟶ S) {s : S _⦋0⦌} (hs : a.app (op ⦋0⦌) v = s) :
    ∃ e : overMappingSpace (Over.mk a) (Over.mk p) ≅ pullback p (SSet.const s : Δ[0] ⟶ S),
      e.hom ≫ pullback.fst _ _ =
        pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a) ≫ evalAtVertex v X := by
  subst hs
  let E (Y : SSet.{u}) : (ihom A).obj Y ≅ Y :=
    { hom := evalAtVertex v Y
      inv := curry (snd A Y)
      hom_inv_id := by
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd,
          ← Category.id_comp (evalAtVertex v Y), HigherToposTheory.comp_evalAtVertex,
          ← Category.assoc, comp_lift, Category.comp_id,
          hA _ (snd A ((ihom A).obj Y) ≫ SSet.const v) (fst _ _), lift_fst_snd, Category.id_comp]
      inv_hom_id := by
        rw [HigherToposTheory.comp_evalAtVertex, uncurry_curry, lift_snd] }
  have h : IsPullback
      (pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a) ≫ evalAtVertex v X)
      (pullback.snd _ _) p (SSet.const (a.app (op ⦋0⦌) v)) := by
    refine (IsPullback.of_hasPullback ((ihom A).map p) (functionSpaceDiagramPoint a)).of_iso
      (Iso.refl _) (E X) (Iso.refl _) (E S) (Category.id_comp _).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (HigherToposTheory.ihom_map_comp_evalAtVertex _ _) ?_
    · refine Eq.trans ?_ (Category.id_comp _).symm
      change functionSpaceDiagramPoint a ≫ evalAtVertex v S = _
      have h := uncurry_functionSpaceDiagramPoint a Δ[0]
      rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const _ : (Δ[0] : SSet.{u}) ⟶ Δ[0]) (𝟙 _),
        Category.id_comp] at h
      rw [HigherToposTheory.comp_evalAtVertex, h, lift_fst_assoc, SSet.const_comp]
  exact ⟨h.isoPullback, h.isoPullback_hom_fst⟩

end HigherAlgebra.Quasicategory
