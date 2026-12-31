module

public import HigherAlgebra.Quasicategory.MappingSpaceProduct
import HigherAlgebra.Quasicategory.HomotopyCategoryOver
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import LeanFormalizations.Quasicategories.HomotopyPullbackFullness
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Equivalences in the pullback along the nerve of a functor

Let `P` be the pullback of a quasicategory `X` over `N(C)` along the nerve of a functor `E ⥤ C`.
A triangle in the homotopy category of `P` commutes if its image in the homotopy category of `X`
commutes and the triangle lies over a composition in `E` (`homMk_comp_eq_of_isPullback`). Hence an
edge of `P` is an equivalence if its images in `X` and in `N(E)` are equivalences
(`isIso_homMk_of_isPullback_nerveMap`).
-/

public section

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C E : Type u} [SmallCategory C] [SmallCategory E] {G : E ⥤ C} {P X : SSet.{u}}
  {a : P ⟶ X} {b : P ⟶ nerve E} {p : X ⟶ nerve C}

/-- The image in `X` of an edge of the pullback over `f` is an edge over `G.map f`. -/
theorem EdgeOver.map_of_isPullback (sq : IsPullback a b p (nerveMap G)) {x y : P _⦋0⦌}
    {e : Edge x y} {M N : E} {f : M ⟶ N} (h : EdgeOver b e f) :
    EdgeOver p (e.map a) (G.map f) :=
  (ConcreteCategory.congr_hom (congr_app sq.w (op ⦋1⦌)) e.edge :
    p.app _ (a.app _ e.edge) = (nerveMap G).app _ (b.app _ e.edge)).trans
      ((congrArg _ h).trans (nerveMap_app_mk₁ G f))

private theorem nerveMap_app_mk₂ {L M N : E} (f : L ⟶ M) (g : M ⟶ N) :
    (nerveMap G).app (op ⦋2⦌) (ComposableArrows.mk₂ f g) =
      ComposableArrows.mk₂ (G.map f) (G.map g) := by
  exact ComposableArrows.ext₂ rfl rfl rfl
    ((Category.id_comp _).trans (Category.comp_id (G.map f))).symm
    ((Category.id_comp _).trans (Category.comp_id (G.map g))).symm

/-- Let `e`, `e'` and `d` be edges of the pullback over `f`, `g` and `f ≫ g`. If `d` is a composite
of `e` and `e'` after projection to `X`, then `d` is a composite of `e` and `e'`. -/
theorem homMk_comp_eq_of_isPullback [P.Quasicategory] [X.Quasicategory]
    (sq : IsPullback a b p (nerveMap G))
    {x y z : P _⦋0⦌} {e : Edge x y} {e' : Edge y z} {d : Edge x z} {L M N : E} {f : L ⟶ M}
    {g : M ⟶ N} (he : EdgeOver b e f) (he' : EdgeOver b e' g) (hd : EdgeOver b d (f ≫ g))
    (h : homMk (e.map a) ≫ homMk (e'.map a) = homMk (d.map a)) :
    homMk e ≫ homMk e' = homMk d := by
  obtain ⟨σ⟩ := nonempty_compStruct_iff.2 h
  obtain ⟨s, hs, hs'⟩ := Types.exists_of_isPullback (sq.app (op ⦋2⦌)) σ.simplex
    (ComposableArrows.mk₂ f g) (((he.map_of_isPullback sq).app_simplex
      (he'.map_of_isPullback sq) σ).trans (nerveMap_app_mk₂ f g).symm)
  have h₂ := (Edge.CompStruct.mk (e₀₁ := e) (e₁₂ := e') (e₀₂ := d) s
    (Types.ext_of_isPullback (sq.app (op ⦋1⦌)) (by rw [SSet.δ_naturality_apply, hs]; exact σ.d₂)
      (by rw [SSet.δ_naturality_apply, hs', nerve.δ₂_mk₂_eq]; exact he.symm))
    (Types.ext_of_isPullback (sq.app (op ⦋1⦌)) (by rw [SSet.δ_naturality_apply, hs]; exact σ.d₀)
      (by rw [SSet.δ_naturality_apply, hs', nerve.δ₀_mk₂_eq]; exact he'.symm))
    (Types.ext_of_isPullback (sq.app (op ⦋1⦌)) (by rw [SSet.δ_naturality_apply, hs]; exact σ.d₁)
      (by rw [SSet.δ_naturality_apply, hs', nerve.δ₁_mk₂_eq]; exact hd.symm)))
  exact nonempty_compStruct_iff.1 ⟨h₂⟩

/-- An edge of a pullback `P` of a quasicategory along the nerve of a functor is an equivalence if
its images in the quasicategory and in the nerve are equivalences. -/
theorem isIso_homMk_of_isPullback_nerveMap [P.Quasicategory] [X.Quasicategory]
    (sq : IsPullback a b p (nerveMap G)) {x y : P _⦋0⦌} {e : Edge x y} {M N : E} {f : M ⟶ N}
    [IsIso f] (he : EdgeOver b e f) (h : IsIso (homMk (e.map a))) : IsIso (homMk e) := by
  obtain ⟨⟨k₀, h₁, h₂⟩⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1 h
  have hy : p.app _ (a.app _ y) = ComposableArrows.mk₀ (G.obj N) :=
    (he.map_of_isPullback sq).target
  have hx : p.app _ (a.app _ x) = ComposableArrows.mk₀ (G.obj M) :=
    (he.map_of_isPullback sq).source
  obtain ⟨g, hg⟩ := exists_edgeOver (p := p) k₀ hy hx
  have hgf : g = G.map (inv f) := by
    rw [Functor.map_inv, ← cancel_epi (G.map f), IsIso.hom_inv_id]
    exact ((he.map_of_isPullback sq).comp h₁ hg).unique (EdgeOver.id hx)
  subst hgf
  let k : Edge (b.app (op ⦋0⦌) y) (b.app (op ⦋0⦌) x) :=
    Edge.mk (ComposableArrows.mk₁ (inv f)) ((nerve.edgeMk (inv f)).src_eq.trans he.target.symm)
      ((nerve.edgeMk (inv f)).tgt_eq.trans he.source.symm)
  obtain ⟨s, rfl, hs⟩ := LeanFormalizations.Quasicategories.exists_edge_of_isPullback sq k₀ k
    (hg.trans (nerveMap_app_mk₁ G (inv f)).symm)
  have hs' : EdgeOver b s (inv f) := congrArg Edge.edge hs
  refine ⟨homMk s, ?_, ?_⟩
  · rw [← HomotopyCategory.homMk_id]
    refine homMk_comp_eq_of_isPullback sq he hs' ((IsIso.hom_inv_id f).symm ▸ EdgeOver.id he.source)
      ?_
    rw [Edge.map_id]
    exact nonempty_compStruct_iff.1 ⟨h₁⟩
  · rw [← HomotopyCategory.homMk_id]
    refine homMk_comp_eq_of_isPullback sq hs' he ((IsIso.inv_hom_id f).symm ▸ EdgeOver.id he.target)
      ?_
    rw [Edge.map_id]
    exact nonempty_compStruct_iff.1 ⟨h₂⟩

end HigherAlgebra.Quasicategory
