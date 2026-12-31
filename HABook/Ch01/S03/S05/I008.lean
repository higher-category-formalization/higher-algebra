module

public import HASpec.Ch01.S03.S05.I008
import HigherAlgebra.DGCategory.Nerve.FullChainComplexes
import HigherAlgebra.DGCategory.Nerve.ModelMaps
import HigherAlgebra.DGCategory.Nerve.Quasicategory

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory
open scoped ZeroObject

universe w v u

/-- Higher Algebra, Definition 1.3.5.8. All complexes are cofibrant. The DG nerve of the
fibrant complexes is unique with its simplex data and embeds in the nerve of all complexes
as the full subcategory on the fibrant vertices. -/
theorem HABook.grothendieckDerivedCategory : HASpec.grothendieckDerivedCategory.{w, v, u} := by
  intro A _ _ _ trivialCofibrations Fibrant ChAll Map d comp IsSub Fam Eqn op NerveData
  let model (Q : ObjectProperty (ChainComplex A ℤ)) {N : SSet} (e : NerveData Q N) :
      (fullChainComplexDGCategory Q).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  let M := (fullChainComplexDGCategory Fibrant).nerveModel
  refine ⟨?_, ⟨M.toSSet, ⟨fun n => (M.equiv n).trans (Equiv.subtypeEquivRight
      isCoherent_fullChainComplexDGCategory_iff), fun m n α s => (M.equiv_map m n α s).trans
        (pullback_fullChainComplexDGCategory _ _)⟩⟩, fun N e => ⟨(model _ e).quasicategory,
    (model _ e).vertex_bijective, fun N' e' => ?_, fun N' e' => ?_⟩⟩
  · intro K k
    exact ⟨fun _ _ _ => ((HomologicalComplex.eval A _ k).map_isZero
      (isZero_zero (ChainComplex A ℤ))).eq_of_tgt _ _⟩
  · obtain ⟨Φ, h, h'⟩ := (model _ e').existsUnique_iso_nerveModel (model _ e)
    exact ⟨Φ, fun n s => Subtype.ext (Subtype.ext_iff.1 (h n s) :),
      fun Ψ hΨ => h' Ψ fun n s => Subtype.ext (Subtype.ext_iff.1 (hΨ n s) :)⟩
  · let f : Fibrant.FullSubcategory → ChAll.FullSubcategory := fun K => ⟨K.obj, trivial⟩
    have hf : Function.Injective f := fun _ _ h =>
      fullSubcategory_obj_injective Fibrant (congrArg (fun K : ChAll.FullSubcategory => K.obj) h)
    let D := fullChainComplexDGCategory ChAll
    let S : (D.induced f).NerveModel := model _ e
    obtain ⟨j, hj, h, hr⟩ := (model _ e').exists_mono_of_injective S hf
    have mem (K : ChAll.FullSubcategory) : K ∈ Set.range f ↔ Fibrant K.obj := by
      constructor
      · rintro ⟨L, rfl⟩
        exact L.property
      · exact fun hK => ⟨⟨K.obj, hK⟩, rfl⟩
    exact ⟨j, hj, h, fun n t => (hr n t).trans (forall_congr' fun i => mem _)⟩
