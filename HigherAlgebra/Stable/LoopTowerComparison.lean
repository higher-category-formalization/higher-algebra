module

public import HigherAlgebra.Limits.EndofunctorTower
public import HigherAlgebra.Stable.ExactFunctor
public import HigherToposTheory.Chapter5.RightExact
import all HigherAlgebra.Limits.EndofunctorTower
import HigherAlgebra.Limits.TowerProjection
import HigherToposTheory.Chapter7.CoefficientSheafIntersection
import all HigherToposTheory.Chapter7.ToposShape.CoherentShapeFunctor
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

/-!
# Left exact functors into an endofunctor tower

In the comparison of HA 1.4.2.24, maps into the tower are families of
functors equipped with coherent isomorphisms. Interchange of the two
functor arguments identifies these isomorphisms with paths in the
functor category. When finite limits are detected by all projections,
left exactness from a stable source can also be checked level by level.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open SSet Opposite HigherToposTheory HigherToposTheory.CoefficientSheafIntersection
open HigherAlgebra.Limits.EndofunctorTower
open SSet.HomotopyCategory (mk objEquiv)
open scoped Simplicial

universe u
namespace HigherAlgebra.Stable
namespace TowerComparison
noncomputable section

variable {C D B X : SSet.{u}}

abbrev LexFun (D X : SSet.{u}) :=
  fullSubcategory ((ihom D).obj X) (fun x => IsLeftExact
    ((functionSpaceVertexEquiv D X).symm (objEquiv x)))

abbrev val (D X : SSet.{u}) := (LexFun D X).ι

theorem factor_path (Q : ObjectProperty X.HomotopyCategory) (g : B ⟶ (ihom J).obj X)
    (h : ∀ j : J _⦋0⦌, ∃ l : B ⟶ (fullSubcategory X Q : SSet.{u}),
      l ≫ (fullSubcategory X Q).ι = g ≫ ev j X) :
    ∃ k : B ⟶ (ihom J).obj (fullSubcategory X Q : SSet.{u}),
      k ≫ (ihom J).map (fullSubcategory X Q).ι = g := by
  have hr : Subcomplex.range (uncurry g) ≤ fullSubcategory X Q := by
    refine range_le_fullSubcategory_of_vertices Q _ ?_
    rintro ⟨j, x⟩
    obtain ⟨l, hl⟩ := h j
    rw [ev, comp_evalAtVertex] at hl
    have m := (mem_fullSubcategory_obj_zero Q _).mp (l.app (op ⦋0⦌) x).property
    change Q (mk ((l ≫ (fullSubcategory X Q).ι).app (op ⦋0⦌) x)) at m
    rw [hl] at m
    have hj : (lift (SSet.const j) (𝟙 B)).app (op ⦋0⦌) x = (j, x) := by
      apply Prod.ext
      · have he := ConcreteCategory.congr_hom
          (congr_app (lift_fst (SSet.const j) (𝟙 B)) (op ⦋0⦌)) x
        have hj' : (SSet.const (X := B) j).app (op ⦋0⦌) x = j := by
          change (J.{u}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op j = j
          have e : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
            SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _)
          rw [e]
          change (J.{u}).map (𝟙 (op ⦋0⦌)) j = j
          rw [CategoryTheory.Functor.map_id]
          rfl
        exact he.trans hj'
      · exact ConcreteCategory.congr_hom
          (congr_app (lift_snd (SSet.const j) (𝟙 B)) (op ⦋0⦌)) x
    change Q (mk ((uncurry g).app (op ⦋0⦌) ((lift (SSet.const j) (𝟙 B)).app (op ⦋0⦌) x))) at m
    rwa [hj] at m
  refine ⟨curry (Subcomplex.lift _ hr), ?_⟩
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_curry, Subcomplex.lift_ι]

abbrev proj (f : C ⟶ C) (D : SSet.{u}) (n : ℕ) := (ihom D).map (level f n)
abbrev track (f : C ⟶ C) (D : SSet.{u}) (n : ℕ) :=
  (ihom D).map (path f n) ≫ (functorSwapIso D J C).hom

theorem track_zero (f : C ⟶ C) (D : SSet.{u}) (n : ℕ) :
    track f D n ≫ ev SSet.coherentIso.x₀ ((ihom D).obj C) = proj f D n := by
  rw [track, ev, Category.assoc, functorSwapIso_hom_evalAtVertex, ← Functor.map_comp]
  exact congrArg (ihom D).map (path_start f n)

theorem track_one (f : C ⟶ C) (D : SSet.{u}) (n : ℕ) :
    track f D n ≫ ev SSet.coherentIso.x₁ ((ihom D).obj C) =
      proj f D (n+1) ≫ (ihom D).map f := by
  rw [track, ev, Category.assoc, functorSwapIso_hom_evalAtVertex, ← Functor.map_comp,
    proj, ← Functor.map_comp]
  exact congrArg (ihom D).map (path_end f n)

variable (f : C ⟶ C) (l : (LexFun D C : SSet.{u}) ⟶ (LexFun D C : SSet.{u}))

-- A family into Fun(D, tower f) and a family into tower l have matching
-- coordinates and coherent isomorphisms, in every simplicial degree.
def Matches (x : B ⟶ (ihom D).obj (tower f)) (y : B ⟶ tower l) : Prop :=
  (∀ n, y ≫ level l n ≫ val D C = x ≫ proj f D n) ∧
  (∀ n, y ≫ path l n ≫ (ihom J).map (val D C) = x ≫ track f D n)

theorem Matches.pre {A : SSet.{u}} {x : B ⟶ (ihom D).obj (tower f)} {y : B ⟶ tower l}
    (h : Matches f l x y) (p : A ⟶ B) : Matches f l (p ≫ x) (p ≫ y) := by
  constructor
  · intro n
    rw [Category.assoc, h.1, Category.assoc]
  · intro n
    rw [Category.assoc, h.2, Category.assoc]

theorem matches_right {x : B ⟶ (ihom D).obj (tower f)} {y z : B ⟶ tower l}
    (h : Matches f l x y) (k : Matches f l x z) : y = z := by
  apply HigherAlgebra.Limits.EndofunctorTower.hom_ext
  · intro n
    apply (cancel_mono (val D C)).mp
    rw [Category.assoc y, Category.assoc z, h.1, k.1]
  · intro n
    let : Mono ((ihom J).map (val D C)) := mono_ihom_map J _
    apply (cancel_mono ((ihom J).map (val D C))).mp
    rw [Category.assoc y, Category.assoc z, h.2, k.2]

theorem matches_left {x z : B ⟶ (ihom D).obj (tower f)} {y : B ⟶ tower l}
    (h : Matches f l x y) (k : Matches f l z y) : x = z := by
  apply uncurry_injective
  apply HigherAlgebra.Limits.EndofunctorTower.hom_ext
  · intro n
    rw [← uncurry_natural_right, ← uncurry_natural_right]
    exact congrArg uncurry ((h.1 n).symm.trans (k.1 n))
  · intro n
    rw [← uncurry_natural_right, ← uncurry_natural_right]
    apply congrArg uncurry
    apply (cancel_mono (functorSwapIso D J C).hom).mp
    rw [Category.assoc, Category.assoc]
    exact (h.2 n).symm.trans (k.2 n)

theorem forward (w : l ≫ val D C = val D C ≫ (ihom D).map f)
    (x : B ⟶ (ihom D).obj (tower f))
    (hx : ∀ n, ∃ z : B ⟶ (LexFun D C : SSet.{u}), z ≫ val D C = x ≫ proj f D n) :
    ∃ y : B ⟶ tower l, Matches f l x y := by
  choose z hz using hx
  have path_mem (n : ℕ) (j : J _⦋0⦌) :
      ∃ q : B ⟶ (LexFun D C : SSet.{u}), q ≫ val D C =
        (x ≫ track f D n) ≫ ev j ((ihom D).obj C) := by
    rcases ToposShape.coherentIso_vertex_eq_x₀_or_x₁ j with rfl | rfl
    · exact ⟨z n, by rw [Category.assoc x, track_zero, hz]⟩
    · refine ⟨z (n+1) ≫ l, ?_⟩
      rw [Category.assoc (z _), w, ← Category.assoc, hz,
        Category.assoc x (track _ _ _), track_one, Category.assoc]
  have lift_exists (n : ℕ) : ∃ q : B ⟶ (ihom J).obj (LexFun D C : SSet.{u}),
      q ≫ (ihom J).map (val D C) = x ≫ track f D n := factor_path _ _ (path_mem n)
  choose q hq using lift_exists
  have evq (j : J _⦋0⦌) (n : ℕ) :
      (q n ≫ ev j _) ≫ val D C = x ≫ track f D n ≫ ev j _ := by
    unfold ev
    rw [Category.assoc (q n), ← ihom_map_comp_evalAtVertex, ← Category.assoc, hq,
      Category.assoc x]
  have h₀ (n : ℕ) : q n ≫ ev SSet.coherentIso.x₀ _ = z n := by
    apply (cancel_mono (val D C)).mp
    rw [evq, track_zero, hz]
  have h₁ (n : ℕ) : q n ≫ ev SSet.coherentIso.x₁ _ = z (n+1) ≫ l := by
    apply (cancel_mono (val D C)).mp
    rw [evq, track_one, Category.assoc (z _), w, ← Category.assoc (z _), hz, Category.assoc x]
  obtain ⟨y, h, k⟩ := exists_lift l z q h₀ h₁
  refine ⟨y, fun n => ?_, fun n => ?_⟩
  · rw [← Category.assoc, h, hz]
  · rw [← Category.assoc, k, hq]

theorem backward (w : l ≫ val D C = val D C ≫ (ihom D).map f)
    (y : B ⟶ tower l) : ∃ x : B ⟶ (ihom D).obj (tower f), Matches f l x y := by
  let p (n : ℕ) := y ≫ level l n ≫ val D C
  let q (n : ℕ) := y ≫ path l n ≫ (ihom J).map (val D C) ≫ (functorSwapIso D J C).inv
  have ends (n : ℕ) (j : J _⦋0⦌) :
      q n ≫ (ihom D).map (ev j C) =
        y ≫ (path l n ≫ ev j _) ≫ val D C := by
    unfold q ev
    rw [Category.assoc y, Category.assoc (path l n), Category.assoc ((ihom J).map _),
      ← functorSwapIso_hom_evalAtVertex, Iso.inv_hom_id_assoc,
      ihom_map_comp_evalAtVertex, Category.assoc (path l n)]
  have e₀ (n : ℕ) : uncurry (q n) ≫ ev SSet.coherentIso.x₀ C = uncurry (p n) := by
    rw [← uncurry_natural_right, ends, path_start]
  have e₁ (n : ℕ) : uncurry (q n) ≫ ev SSet.coherentIso.x₁ C =
      uncurry (p (n+1)) ≫ f := by
    rw [← uncurry_natural_right, ends, path_end, Category.assoc (level l _), w,
      ← uncurry_natural_right]
    unfold p
    rw [Category.assoc y (level l _ ≫ _), Category.assoc (level l _)]
  obtain ⟨r, hr, hs⟩ := exists_lift f (fun n => uncurry (p n)) (fun n => uncurry (q n)) e₀ e₁
  refine ⟨curry r, fun n => ?_, fun n => ?_⟩
  · change p n = _
    apply uncurry_injective
    rw [proj, uncurry_natural_right, uncurry_curry, hr]
  · have h : curry r ≫ (ihom D).map (path f n) = q n := by
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, hs]
    rw [track, ← Category.assoc (curry r), h]
    unfold q
    rw [Category.assoc y, Category.assoc (path l _), Category.assoc ((ihom J).map _),
      Iso.inv_hom_id, Category.comp_id]

def Lands (g : B ⟶ (ihom D).obj X) : Prop :=
  ∀ s : B _⦋0⦌, IsLeftExact ((functionSpaceVertexEquiv _ _).symm (g.app (op ⦋0⦌) s))

theorem factor_iff (g : B ⟶ (ihom D).obj X) :
    (∃ p : B ⟶ (LexFun D X : SSet.{u}), p ≫ val D X = g) ↔ Lands g := by
  constructor
  · rintro ⟨p, rfl⟩ s
    exact (mem_fullSubcategory_obj_zero _ _).mp (p.app (op ⦋0⦌) s).property
  · intro h
    have hr : Subcomplex.range g ≤ LexFun D X := range_le_fullSubcategory_of_vertices _ g h
    exact ⟨Subcomplex.lift _ hr, Subcomplex.lift_ι _ _⟩

variable [D.Quasicategory] [C.Quasicategory]

theorem lex_levels (hd : IsStable D)
    (test : ∀ (K : SSet.{u}) [K.Finite] (c : simplicialLeftCone K ⟶ tower f),
      IsLimitDiagram c ↔ ∀ n : ℕ, IsLimitDiagram (c ≫ level f n))
    (g : B ⟶ (ihom D).obj (tower f)) :
    Lands g ↔ ∀ n, Lands (g ≫ proj f D n) := by
  let : ∀ n, ((Y f).obj (op n)).Quasicategory := fun _ => inferInstanceAs C.Quasicategory
  let : (tower f).Quasicategory := HigherAlgebra.Limits.quasicategory_towerHomotopyEqualizer (Y f)
  let F (s : B _⦋0⦌) := (functionSpaceVertexEquiv D (tower f)).symm (g.app (op ⦋0⦌) s)
  have e (n : ℕ) (s : B _⦋0⦌) :
      (functionSpaceVertexEquiv D C).symm ((g ≫ proj f D n).app (op ⦋0⦌) s) =
        F s ≫ level f n := by
    apply (functionSpaceVertexEquiv D C).injective
    rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_post]
    unfold F
    rw [Equiv.apply_symm_apply]
    rfl
  constructor
  · intro h n s
    rw [e, ← preservesFiniteLimits_iff_isLeftExact hd]
    intro K _ q hq
    erw [← Category.assoc]
    exact (test K _).mp ((preservesFiniteLimits_iff_isLeftExact hd).mpr (h s) K q hq) n
  · intro h s
    apply (preservesFiniteLimits_iff_isLeftExact hd).mp
    intro K _ q hq
    apply (test K _).mpr
    intro n
    have hn := h n s
    rw [e] at hn
    erw [Category.assoc]
    exact (preservesFiniteLimits_iff_isLeftExact hd).mpr hn K q hq

theorem compare (hd : IsStable D)
    (test : ∀ (K : SSet.{u}) [K.Finite] (c : simplicialLeftCone K ⟶ tower f),
      IsLimitDiagram c ↔ ∀ n : ℕ, IsLimitDiagram (c ≫ level f n))
    (w : l ≫ val D C = val D C ≫ (ihom D).map f) :
    ∃ i : (LexFun D (tower f) : SSet.{u}) ≅ tower l, ∀ n,
      (i.hom ≫ level l n) ≫ val D C = val D (tower f) ≫ proj f D n := by
  have hh : Lands (val D (tower f)) := (factor_iff _).mp ⟨𝟙 _, Category.id_comp _⟩
  obtain ⟨u, hu⟩ := forward f l w (val D (tower f))
    (fun n => (factor_iff _).mpr ((lex_levels f hd test _).mp hh n))
  obtain ⟨x, hx⟩ := backward f l w (𝟙 (tower l))
  have h : Lands x := by
    apply (lex_levels f hd test _).mpr
    intro n
    apply (factor_iff _).mp
    exact ⟨level l n, (Category.id_comp _).symm.trans (hx.1 n)⟩
  obtain ⟨v, hv⟩ := (factor_iff _).mpr h
  subst x
  have vu : v ≫ u = 𝟙 _ := matches_right f l (hu.pre f l v) hx
  have uv : u ≫ v = 𝟙 _ := by
    apply (cancel_mono (val D (tower f))).mp
    have h' := hx.pre f l u
    rw [Category.comp_id] at h'
    rw [Category.assoc, Category.id_comp]
    exact matches_left f l h' hu
  refine ⟨⟨u, v, uv, vu⟩, fun n => ?_⟩
  rw [Category.assoc]
  exact hu.1 n

end
end TowerComparison

open HigherAlgebra.Limits.EndofunctorTower

/-- Let finite limits in an endofunctor tower be detected levelwise. For a
stable source, the full subcategory of left exact functors into this tower
is isomorphic to the tower of left exact functors, compatibly with all
level projections. The transition map is a lift of postcomposition. -/
public theorem leftExactFunctorTowerIso {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ C) (hd : IsStable D)
    (test : ∀ (K : SSet.{u}) [K.Finite] (c : simplicialLeftCone K ⟶ tower f),
      IsLimitDiagram c ↔ ∀ n : ℕ, IsLimitDiagram (c ≫ level f n)) :
    let L (X : SSet.{u}) := fullSubcategory ((ihom D).obj X) fun x =>
      IsLeftExact ((functionSpaceVertexEquiv D X).symm (objEquiv x))
    ∀ l : (L C : SSet.{u}) ⟶ (L C : SSet.{u}),
      l ≫ (L C).ι = (L C).ι ≫ (ihom D).map f →
      ∃ i : (L (tower f) : SSet.{u}) ≅ tower l, ∀ n : ℕ,
        (i.hom ≫ level l n) ≫ (L C).ι = (L (tower f)).ι ≫ (ihom D).map (level f n) := by
  intro _ l w
  exact TowerComparison.compare f l hd test w

end HigherAlgebra.Stable
