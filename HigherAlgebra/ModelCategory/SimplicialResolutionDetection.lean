module

public import HigherAlgebra.ModelCategory.SimplicialResolutionFibrations
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

/-!
# Detection of weak equivalences by simplicial resolutions

Let `T` be a functorial simplicial resolution in a model category, and let `g : a ⟶ b` be a map
between cofibrant objects. We show that `g` is a weak equivalence if restriction along `g` is a weak
homotopy equivalence on the simplicial sets of maps to the resolutions of `a` and `b`
(`SimplicialResolution.weakEquivalence_of_mapsTo`).

A vertex of the simplicial set of maps `x ⟶ T y` gives a map from `x` to `y` in the homotopy
category, and vertices that are joined by an edge give the same map. So the hypothesis provides an
inverse of `g` in the homotopy category.
-/

public section

open CategoryTheory CategoryTheory.Prod Limits MorphismProperty HomotopicalAlgebra Opposite
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe w v u

namespace HigherAlgebra

variable {A : Type u} [Category.{v} A] [ModelCategory A]

private theorem exists_edge_of_homotopy {K L : SSet.{w}} {f g : K ⟶ L} (H : SSet.Homotopy f g)
    (x : K _⦋0⦌) : ∃ e : L _⦋1⦌, L.δ 1 e = f.app _ x ∧ L.δ 0 e = g.app _ x := by
  refine ⟨H.h.app (op ⦋1⦌) (K.σ 0 x, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)), ?_, ?_⟩
  · refine (NatTrans.naturality_apply H.h (SimplexCategory.δ (1 : Fin 2)).op _).symm.trans ?_
    refine Eq.trans ?_ (congrArg (fun h : K ⟶ L ↦ h.app (op ⦋0⦌) x) H.h₀)
    refine congrArg (H.h.app (op ⦋0⦌)) (Prod.ext (K.δ_comp_σ_succ_apply (i := (0 : Fin 1)) x) ?_)
    ext i
    fin_cases i
    rfl
  · refine (NatTrans.naturality_apply H.h (SimplexCategory.δ (0 : Fin 2)).op _).symm.trans ?_
    refine Eq.trans ?_ (congrArg (fun h : K ⟶ L ↦ h.app (op ⦋0⦌) x) H.h₁)
    refine congrArg (H.h.app (op ⦋0⦌)) (Prod.ext (K.δ_comp_σ_self_apply (i := (0 : Fin 1)) x) ?_)
    ext i
    fin_cases i
    rfl

variable (A) in
private abbrev toHo : A ⥤ (weakEquivalences A).Localization := (weakEquivalences A).Q

/-- Two vertices of the simplicial set of maps `x ⟶ Y` that are joined by an edge are equal in the
homotopy category, if `Y` is weakly equivalent to a constant simplicial object. -/
private theorem map_eq_of_edge {Y : SimplicialObject A} {y : A}
    (u : (SimplicialObject.const A).obj y ⟶ Y) (hu : ∀ n, weakEquivalences A (u.app n)) {x : A}
    (e : x ⟶ Y _⦋1⦌) : (toHo A).map (e ≫ Y.δ 1) = (toHo A).map (e ≫ Y.δ 0) := by
  have hσ : weakEquivalences A (Y.σ (0 : Fin 1)) := by
    have h : u.app (op ⦋0⦌) ≫ Y.σ (0 : Fin 1) = u.app (op ⦋1⦌) :=
      (u.naturality (SimplexCategory.σ (0 : Fin 1)).op).symm.trans (Category.id_comp _)
    exact (weakEquivalences A).of_precomp _ _ (hu _) (h ▸ hu _)
  have := Localization.inverts (toHo A) (weakEquivalences A) _ hσ
  have h₁ : Y.σ (0 : Fin 1) ≫ Y.δ 1 = 𝟙 _ := Y.δ_comp_σ_succ (i := 0)
  have h₀ : Y.σ (0 : Fin 1) ≫ Y.δ 0 = 𝟙 _ := Y.δ_comp_σ_self (i := 0)
  have h : (toHo A).map (Y.δ (1 : Fin 2)) = (toHo A).map (Y.δ 0) := by
    rw [← cancel_epi ((toHo A).map (Y.σ (0 : Fin 1))), ← Functor.map_comp, ← Functor.map_comp,
      h₁, h₀]
  rw [Functor.map_comp, Functor.map_comp, h]

/-- Let `T` be a simplicial resolution. A map `g` between cofibrant objects is a weak equivalence if
restriction along `g` is a weak homotopy equivalence for the simplicial sets of maps to the
resolutions of both objects. -/
theorem SimplicialResolution.weakEquivalence_of_mapsTo [LocallySmall.{w} A]
    [HasLimitsOfSize.{w, w} A] [HasColimitsOfSize.{w, w} A] (T : SimplicialResolution A) {a b : A}
    [IsCofibrant a] [IsCofibrant b] (g : a ⟶ b)
    (ha : simplicialGeometricWeakEquivalences ((mapsTo (T.obj.obj a)).map g.op))
    (hb : simplicialGeometricWeakEquivalences ((mapsTo (T.obj.obj b)).map g.op)) :
    WeakEquivalence g := by
  have hu (y : A) (n) : weakEquivalences A ((T.unit.app y).app n) :=
    (T.trivialCofibrations_unit y n).2
  have (x y : A) [IsCofibrant x] : ((mapsTo (T.obj.obj y)).obj (op x)).KanComplex :=
    kanComplex_mapsTo_obj.{w} (T.isInjectivelyFibrant y) (T.unit.app y) (hu y) x
  have hinv {x x' y : A} [IsCofibrant x] [IsCofibrant x'] (f : x ⟶ x')
      (hf : simplicialGeometricWeakEquivalences ((mapsTo (T.obj.obj y)).map f.op)) :
      HasSimplicialHomotopyInverse ((mapsTo (T.obj.obj y)).map f.op) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hf)
  have edge {x y : A} {v v' : x ⟶ (T.obj.obj y) _⦋0⦌}
      (h : ∃ e : x ⟶ (T.obj.obj y) _⦋1⦌, e ≫ (T.obj.obj y).δ 1 = v ∧ e ≫ (T.obj.obj y).δ 0 = v') :
      (toHo A).map v = (toHo A).map v' := by
    obtain ⟨e, rfl, rfl⟩ := h
    exact map_eq_of_edge (T.unit.app y) (hu y) e
  rw [weakEquivalence_iff_localization_isIso]
  obtain ⟨k, -, ⟨H⟩⟩ := hinv g ha
  let η (y : A) : y ⟶ (T.obj.obj y) _⦋0⦌ := (T.unit.app y).app (op ⦋0⦌)
  let t : (T.obj.obj a) _⦋0⦌ ⟶ (T.obj.obj b) _⦋0⦌ := (T.obj.map g).app (op ⦋0⦌)
  have hη (y : A) : IsIso ((toHo A).map (η y)) :=
    Localization.inverts (toHo A) (weakEquivalences A) _ (hu y _)
  let h : b ⟶ (T.obj.obj a) _⦋0⦌ := k.app (op ⦋0⦌) (η a)
  have h₁ : (toHo A).map (g ≫ h) = (toHo A).map (η a) := edge (exists_edge_of_homotopy H (η a))
  have ht : g ≫ η b = η a ≫ t := (NatTrans.congr_app (T.unit.naturality g) (op ⦋0⦌))
  obtain ⟨k', ⟨H'⟩, -⟩ := hinv g hb
  have h₂ : (toHo A).map (h ≫ t) = (toHo A).map (η b) := by
    obtain ⟨e, he₁, he₀⟩ := exists_edge_of_homotopy H (η a)
    let e : a ⟶ (T.obj.obj a) _⦋1⦌ := e
    let e' : a ⟶ (T.obj.obj b) _⦋1⦌ := e ≫ (T.obj.map g).app (op ⦋1⦌)
    have hδ (i : Fin 2) : e' ≫ (T.obj.obj b).δ i = (e ≫ (T.obj.obj a).δ i) ≫ t := by
      rw [Category.assoc, Category.assoc]
      exact congrArg (e ≫ ·) ((T.obj.map g).naturality (SimplexCategory.δ i).op).symm
    have he₁' : e' ≫ (T.obj.obj b).δ 1 = g ≫ h ≫ t :=
      (hδ 1).trans ((congrArg (· ≫ t) he₁).trans (Category.assoc _ _ _))
    have he₀' : e' ≫ (T.obj.obj b).δ 0 = g ≫ η b :=
      (hδ 0).trans ((congrArg (· ≫ t) he₀).trans ht.symm)
    have h₃ : (toHo A).map (k'.app (op ⦋0⦌) (g ≫ h ≫ t)) =
        (toHo A).map (k'.app (op ⦋0⦌) (g ≫ η b)) := edge ⟨k'.app (op ⦋1⦌) e',
          (NatTrans.naturality_apply k' (SimplexCategory.δ (1 : Fin 2)).op e').symm.trans
            (congrArg (k'.app (op ⦋0⦌)) he₁'),
          (NatTrans.naturality_apply k' (SimplexCategory.δ (0 : Fin 2)).op e').symm.trans
            (congrArg (k'.app (op ⦋0⦌)) he₀')⟩
    have h₄ (v : b ⟶ (T.obj.obj b) _⦋0⦌) :
        (toHo A).map (k'.app (op ⦋0⦌) (g ≫ v)) = (toHo A).map v :=
      edge (exists_edge_of_homotopy H' v)
    exact (h₄ _).symm.trans (h₃.trans (h₄ _))
  rw [Functor.map_comp] at h₁ h₂
  have hh : IsIso ((toHo A).map h) := by
    have : IsIso ((toHo A).map h ≫ (toHo A).map t) := h₂ ▸ hη b
    have : Mono ((toHo A).map h) := mono_of_mono _ ((toHo A).map t)
    have : IsSplitEpi ((toHo A).map h) :=
      ⟨⟨⟨inv ((toHo A).map (η a)) ≫ (toHo A).map g, by rw [Category.assoc, h₁, IsIso.inv_hom_id]⟩⟩⟩
    exact isIso_of_mono_of_isSplitEpi _
  have : IsIso ((toHo A).map g ≫ (toHo A).map h) := h₁ ▸ hη a
  exact (isIso_comp_right_iff _ ((toHo A).map h)).1 this

end HigherAlgebra
