module

public import HigherAlgebra.Quasicategory.FiberwiseDiagrams
public import HigherAlgebra.Quasicategory.FunctionSpaceExchange
public import HigherAlgebra.Quasicategory.MapsOverSubcategory

/-!
# Maps over a base to the diagrams in the fibers

Let `a : P ⟶ S` and `p : X ⟶ S` be maps of simplicial sets and let `K` be a simplicial set. A map
over `S` from `P` to the diagrams of shape `K` in the fibers of `p` is the same as a diagram of
shape `K` of maps over `S` from `P` to `X`. This is the exchange of the variables `P` and `K`.

We prove it for full simplicial subsets (`exists_iso_mapsOverSubcomplex_fiberwiseDiagrams`). The
property of maps to the diagrams has to hold if and only if the value at each vertex of `K` has the
given property of maps to `X`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (comp_evalAtVertex evalAtVertex)
open HigherToposTheory.CoefficientSheafIntersection (functorSwapHom
  functorSwapHom_comp_functorSwapHom functorSwapHom_comp_functorSwapHom_assoc)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {K P X S T : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S}

/-- The vertices of a composite with `(ihom P).map f`. -/
private theorem functionSpaceVertexEquiv_symm_comp_map {Y : SSet.{u}} (G : T ⟶ (ihom P).obj Y)
    (f : Y ⟶ X) (t : T _⦋0⦌) :
    (functionSpaceVertexEquiv P X).symm ((G ≫ (ihom P).map f).app (op ⦋0⦌) t) =
      (functionSpaceVertexEquiv P Y).symm (G.app (op ⦋0⦌) t) ≫ f := by
  obtain ⟨g, hg⟩ := (functionSpaceVertexEquiv P Y).surjective (G.app (op ⦋0⦌) t)
  rw [← hg, Equiv.symm_apply_apply, Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_post, hg]
  rfl

/-- The value of a constant map at a vertex. -/
private theorem const_app_zero {A B : SSet.{u}} (b : B _⦋0⦌) (x : A _⦋0⦌) :
    (SSet.const b : A ⟶ B).app (op ⦋0⦌) x = b := by
  change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from SimplexCategory.hom_zero_zero _]
  exact ConcreteCategory.congr_hom (B.map_id _) b

/-- The constant family with value `a` has the value `a` at each vertex. -/
private theorem functionSpaceVertexEquiv_symm_const (a : P ⟶ S) (t : T _⦋0⦌) :
    (functionSpaceVertexEquiv P S).symm
      ((stdSimplex.isTerminalObj₀.from T ≫ functionSpaceDiagramPoint a).app (op ⦋0⦌) t) = a := by
  have h : functionSpaceDiagramPoint a = SSet.const (functionSpaceVertexEquiv P S a) :=
    SSet.yonedaEquiv_symm_zero _
  rw [h, SSet.comp_const, const_app_zero, Equiv.symm_apply_apply]

/-- The value of a map of two variables at a pair of vertices. -/
private theorem uncurry_app_zero {Y : SSet.{u}} (G : T ⟶ (ihom K).obj Y) (k : K _⦋0⦌)
    (t : T _⦋0⦌) :
    (uncurry G).app (op ⦋0⦌) (k, t) = (G ≫ evalAtVertex k Y).app (op ⦋0⦌) t := by
  rw [comp_evalAtVertex]
  exact congrArg ((uncurry G).app (op ⦋0⦌)) (Prod.ext (const_app_zero k t).symm rfl)

/-- The value of an exchanged map at a vertex `k` is composition with the evaluation at `k`. -/
private theorem functorSwapHom_evalAtVertex (P K X : SSet.{u}) (k : K _⦋0⦌) :
    functorSwapHom P K X ≫ evalAtVertex k _ = (ihom P).map (evalAtVertex k X) :=
  HigherToposTheory.CoefficientSheafIntersection.functorSwapIso_hom_evalAtVertex P K X k

variable {Q : (P ⟶ fiberwiseDiagrams K p) → Prop} {Q' : (P ⟶ X) → Prop}

/-- Diagrams of shape `K` of maps over `S` with the property `Q'` are the same as maps over `S` to
the diagrams in the fibers with the property `Q`, if `Q` is the property that the value at each
vertex of `K` has the property `Q'`. The isomorphism is the exchange of the two variables. -/
theorem exists_iso_mapsOverSubcomplex_fiberwiseDiagrams
    (hQ : ∀ F, F ≫ fiberwiseDiagrams.proj K p = a →
      (Q F ↔ ∀ k : K _⦋0⦌, Q' (F ≫ fiberwiseDiagrams.ι K p ≫ evalAtVertex k X))) :
    ∃ e : (mapsOverSubcomplex a (fiberwiseDiagrams.proj K p) Q : SSet.{u}) ≅
        (ihom K).obj (mapsOverSubcomplex a p Q' : SSet.{u}),
      e.hom ≫ (ihom K).map (mapsOverInclusion a p Q') =
        mapsOverInclusion a (fiberwiseDiagrams.proj K p) Q ≫
          (ihom P).map (fiberwiseDiagrams.ι K p) ≫ functorSwapHom P K X := by
  let i := mapsOverInclusion a (fiberwiseDiagrams.proj K p) Q
  let j := mapsOverInclusion a p Q'
  have pb : IsPullback ((ihom P).map (fiberwiseDiagrams.ι K p))
      ((ihom P).map (fiberwiseDiagrams.proj K p)) ((ihom P).map ((ihom K).map p))
      ((ihom P).map (curry (snd K S))) :=
    (IsPullback.of_hasPullback _ _).map (ihom P)
  have hi : i ≫ (ihom P).map (fiberwiseDiagrams.proj K p) =
      stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint a :=
    mapsOverInclusion_comp_map _ _ _
  have hj : j ≫ (ihom P).map p = stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint a :=
    mapsOverInclusion_comp_map _ _ _
  -- from maps to diagrams to diagrams of maps
  let G := i ≫ (ihom P).map (fiberwiseDiagrams.ι K p) ≫ functorSwapHom P K X
  have hG (k : K _⦋0⦌) : G ≫ evalAtVertex k _ =
      i ≫ (ihom P).map (fiberwiseDiagrams.ι K p ≫ evalAtVertex k X) := by
    simp only [G, Category.assoc, functorSwapHom_evalAtVertex, Functor.map_comp]
  obtain ⟨L, hL⟩ := exists_comp_mapsOverInclusion (a := a) (p := p) (Q := Q') (uncurry G) (by
      rw [← uncurry_natural_right]
      simp only [G, Category.assoc]
      rw [← functorSwapHom_naturality, pb.w_assoc, reassoc_of% hi,
        comp_map_curry_snd_functorSwapHom, uncurry_natural_left, uncurry_curry, ← Category.assoc]
      exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)) (by
      rintro ⟨k, t⟩
      rw [uncurry_app_zero, hG, functionSpaceVertexEquiv_symm_comp_map]
      refine (hQ _ ?_).1 (prop_of_mapsOverSubcomplex t) k
      rw [← functionSpaceVertexEquiv_symm_comp_map, hi, functionSpaceVertexEquiv_symm_const])
  have hφ : curry L ≫ (ihom K).map j = G := by
    rw [← curry_natural_right, hL, curry_uncurry]
  -- from diagrams of maps to maps to diagrams
  let J := (ihom K).map j ≫ functorSwapHom K P X
  have hJ : J ≫ (ihom P).map ((ihom K).map p) = (stdSimplex.isTerminalObj₀.from _ ≫
      functionSpaceDiagramPoint a) ≫ (ihom P).map (curry (snd K S)) := by
    have h : (ihom K).map j ≫ (ihom K).map ((ihom P).map p) =
        (stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint a) ≫
          (ihom P).map (curry (snd K S)) ≫ functorSwapHom P K S := by
      rw [comp_map_curry_snd_functorSwapHom, ← Functor.map_comp, hj]
      apply uncurry_injective
      rw [uncurry_curry, uncurry_eq, ihom.ev_naturality, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, ← functorSwapHom_naturality, reassoc_of% h,
      functorSwapHom_comp_functorSwapHom, Category.comp_id, Category.assoc]
  let M := pb.lift _ _ hJ
  have hM : M ≫ (ihom P).map (fiberwiseDiagrams.ι K p) = J := pb.lift_fst _ _ _
  have hM' : M ≫ (ihom P).map (fiberwiseDiagrams.proj K p) = _ := pb.lift_snd _ _ _
  obtain ⟨ψ, hψ⟩ := exists_comp_mapsOverInclusion (Q := Q) M hM' (by
    intro t
    refine (hQ _ ?_).2 fun k ↦ ?_
    · rw [← functionSpaceVertexEquiv_symm_comp_map, hM', functionSpaceVertexEquiv_symm_const]
    · have h : M ≫ (ihom P).map (fiberwiseDiagrams.ι K p ≫ evalAtVertex k X) =
          evalAtVertex k _ ≫ j := by
        rw [Functor.map_comp, reassoc_of% hM, ← functorSwapHom_evalAtVertex, Category.assoc,
          functorSwapHom_comp_functorSwapHom_assoc, HigherToposTheory.ihom_map_comp_evalAtVertex]
      rw [← functionSpaceVertexEquiv_symm_comp_map, h]
      exact prop_of_mapsOverSubcomplex ((evalAtVertex k _).app (op ⦋0⦌) t))
  change ψ ≫ i = M at hψ
  refine ⟨⟨curry L, ψ, ?_, ?_⟩, hφ⟩
  · rw [← cancel_mono i]
    refine pb.hom_ext ?_ ?_
    · rw [Category.assoc (curry L), hψ, Category.assoc, hM, reassoc_of% hφ, Category.id_comp]
      simp only [G, Category.assoc, functorSwapHom_comp_functorSwapHom, Category.comp_id]
    · simp only [Category.assoc, hi]
      simp only [← Category.assoc]
      exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rw [← cancel_mono ((ihom K).map j), Category.assoc, hφ, Category.id_comp]
    simp only [G]
    rw [reassoc_of% hψ, reassoc_of% hM, Category.assoc, functorSwapHom_comp_functorSwapHom,
      Category.comp_id]

end HigherAlgebra.Quasicategory
