module

public import HigherAlgebra.DGCategory.Nerve.StrictCones
public import HigherAlgebra.Localization.OvercategoryCriterion
public import HigherAlgebra.SimplicialSet.PresheafElements
import HigherAlgebra.DGCategory.Nerve.Induced
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherAlgebra.SimplicialSet.OvercategorySimplices

/-!
# Overcategories of the differential graded nerve over the underlying category

Let `D` be a differential graded category with an underlying category `C`, and let `M` be a model of
its differential graded nerve. For an object `Y`, the normalized families of the complexes
`D.Map X Y` form a simplicial presheaf on `C`. We compare the diagonal of its elements with the base
change of the overcategory of `Y` along the map from the nerve of `C` to `M`. A chain of `C` with a
normalized family at its last object gives the cone of the module
`HigherAlgebra.DGCategory.Nerve.StrictCones`.

This comparison is bijective on the fibers over the vertices of the nerve of `C`. So it is an
equivalence after inverting any set of morphisms of `C`. The object `Y` with its identity is a
terminal object of the elements in degree `0`. We conclude that `Y` is equivalent to the base change
of its overcategory after inverting `W`, if the maps from degree `0` to the other degrees are
equivalences after inverting `W`.
-/

public section

open CategoryTheory Limits Opposite Finset HigherToposTheory
open HigherToposTheory.BisimplicialDiagonal
open HigherAlgebra.DoldKan HigherAlgebra.Localization HigherAlgebra.Overcategory
open LeanFormalizations.Quasicategories
open HigherAlgebra.RightMappingSpace (extendLast extendLast_castSucc extendLast_last)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory

variable {k : Type v} [CommRing k] {C : Type u} [SmallCategory C] {D : DGCategory.{u, u} k C}

/-- The complexes `D.Map X Y` as a presheaf in `X` on the underlying category. -/
@[expose] def UnderlyingCategory.mapPresheaf (U : D.UnderlyingCategory) (Y : C) :
    Cᵒᵖ ⥤ ChainComplex (ModuleCat.{u} k) ℤ where
  obj X := D.Map X.unop Y
  map f := U.precomp f.unop Y
  map_id X := by
    ext m z
    exact U.precomp_id_apply X.unop Y z
  map_comp f g := by
    ext m z
    exact U.precomp_comp_apply g.unop f.unop Y z

/-- The simplicial sets of normalized families of `D.Map X Y` as a presheaf in `X`. -/
@[expose] def UnderlyingCategory.familyPresheaf (U : D.UnderlyingCategory) (Y : C) :
    Cᵒᵖ ⥤ SSet.{u} :=
  U.mapPresheaf Y ⋙ normalizedFamiliesFunctor k

variable (U : D.UnderlyingCategory) (M : D.NerveModel) (Y : C)

/-- The vertex of the nerve of `C` at `Y`. -/
private abbrev base (Y : C) : (CategoryTheory.nerve C) _⦋0⦌ := nerveEquiv.symm Y

/-- The vertex of `M` at `Y`. -/
private noncomputable abbrev vertexAt : M.toSSet _⦋0⦌ :=
  (M.ofDiagram U (𝟭 C)).app (op ⦋0⦌) (base Y)

/-- The overcategory of the vertex at `Y`. -/
private noncomputable abbrev overAt : SSet.{u} :=
  leftJoinExtensions (SSet.const (vertexAt U M Y) : (Δ[0] : SSet.{u}) ⟶ M.toSSet)

/-- The set of `n`-simplices of the diagonal of the elements of `U.familyPresheaf Y`. -/
private abbrev Elt (n : ℕ) : Type u :=
  ComposableArrows (U.familyPresheaf Y ⋙ (evaluation _ _).obj (op ⦋n⦌)).Elementsᵒᵖ n

variable {U M Y}

/-- The relation between a chain of elements and a simplex of the overcategory. -/
private def IsCone {n : ℕ} (c : Elt U Y n) (s : (overAt U M Y) _⦋n⦌) : Prop :=
  ∃ f : ConeFamily (D.Map (c.obj (Fin.last n)).unop.obj.unop Y) n,
    f.toSimplexFamily = (c.obj (Fin.last n)).unop.val.1 ∧
      IsStrictCone U (c ⋙ (Functor.Elements.π _).leftOp) f (M.equiv (n + 1) (toSimplex s)).1

private theorem last_vertex_eq_iff {n : ℕ} {t : M.toSSet _⦋n + 1⦌} :
    M.toSSet.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op t = vertexAt U M Y ↔
      (M.equiv (n + 1) t).1.1 (Fin.last (n + 1)) = Y := by
  rw [← M.vertex_bijective.1.eq_iff, M.vertex_map_const]
  exact Eq.congr_right (M.vertex_ofDiagram U (𝟭 C) (base Y))

private theorem exists_isCone (M : D.NerveModel) {n : ℕ} (c : Elt U Y n) :
    ∃ s : (overAt U M Y) _⦋n⦌, IsCone c s := by
  obtain ⟨f, hf⟩ := (ConeFamily.equiv _ n).surjective (c.obj (Fin.last n)).unop.val
  obtain ⟨T, hT⟩ := exists_isStrictCone U (c ⋙ (Functor.Elements.π _).leftOp) f.1
  obtain ⟨t, ht⟩ := (M.equiv (n + 1)).surjective ⟨T, hT.isCoherent f.2⟩
  obtain rfl : (M.equiv (n + 1) t).1 = T := congrArg Subtype.val ht
  obtain ⟨s, hs⟩ := (exists_toSimplex_eq_iff t).2 ((last_vertex_eq_iff (U := U)).2 hT.obj_last)
  rw [← hs] at hT
  exact ⟨s, f.1, congrArg Subtype.val hf, hT⟩

private theorem IsCone.eq {n : ℕ} {c : Elt U Y n} {s s' : (overAt U M Y) _⦋n⦌} (h : IsCone c s)
    (h' : IsCone c s') : s = s' := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨f', hf', h'⟩ := h'
  obtain rfl := ConeFamily.toSimplexFamily_injective (hf.trans hf'.symm)
  exact toSimplex_injective ((M.equiv (n + 1)).injective (Subtype.ext (h.eq h')))

/-- The projection of a cone is the image of the chain. -/
private theorem IsCone.projection {n : ℕ} {c : Elt U Y n} {s : (overAt U M Y) _⦋n⦌}
    (h : IsCone c s) : (leftJoinExtensionsProjection (SSet.const (vertexAt U M Y))).app (op ⦋n⦌) s =
      (M.ofDiagram U (𝟭 C)).app (op ⦋n⦌) (c ⋙ (Functor.Elements.π _).leftOp) := by
  obtain ⟨f, hf, h⟩ := h
  rw [← δ_last_toSimplex]
  refine (M.equiv n).injective (Subtype.ext ?_)
  refine (M.equiv_map _ _ (SimplexCategory.δ (Fin.last (n + 1))) _).trans (Eq.trans ?_
    (h.base.trans (M.equiv_ofDiagram U (𝟭 C) (c ⋙ (Functor.Elements.π _).leftOp)).symm))
  congr 1
  ext i : 2
  exact Fin.succAbove_last_apply i

/-- The relation between chains and simplices is compatible with monotone maps. -/
private theorem IsCone.map {n l : ℕ} {c : Elt U Y n} {s : (overAt U M Y) _⦋n⦌} (h : IsCone c s)
    (α : ⦋l⦌ ⟶ ⦋n⦌) : IsCone
      (ComposableArrows.whiskerLeft (c ⋙ (NatTrans.mapElements (Functor.whiskerLeft
        (U.familyPresheaf Y) ((evaluation _ _).map α.op))).op) α.toOrderHom.monotone.functor)
      ((overAt U M Y).map α.op s) := by
  obtain ⟨f, hf, h⟩ := h
  let g := (c.map (homOfLE (Fin.le_last (α.toOrderHom (Fin.last l))))).unop
  obtain ⟨f', hf'⟩ := (ConeFamily.equiv _ l).surjective
    ⟨(f.toSimplexFamily.pullback α).map (U.precomp g.hom.unop Y), by
      rw [hf]; exact ((c.obj (Fin.last n)).unop.val.2.pullback α).map _⟩
  have hf' : f'.1.toSimplexFamily = _ := congrArg Subtype.val hf'
  refine ⟨f'.1, hf'.trans ?_, ?_⟩
  · exact (congrArg (fun F => (SimplexFamily.pullback α F).map (U.precomp g.hom.unop Y)) hf).trans
      (congrArg (fun x : ((U.familyPresheaf Y).obj (c.obj (α.toOrderHom (Fin.last l))).unop.obj)
        _⦋n⦌ => SimplexFamily.pullback α x.1) g.map_val)
  · have e : (M.equiv (l + 1) (toSimplex ((overAt U M Y).map α.op s))).1 =
        D.pullback (extendLast α.toOrderHom) (M.equiv (n + 1) (toSimplex s)).1 := by
      rw [toSimplex_map]
      exact M.equiv_map _ _ _ _
    rw [e]
    exact h.pullback α hf'

variable (U M Y)

/-- The simplex of the overcategory that belongs to a chain of elements. -/
private noncomputable def toOver :
    (diagonalOver (elementsOver (U.familyPresheaf Y))).left ⟶ overAt U M Y where
  app n := ↾fun c => (exists_isCone (U := U) (Y := Y) (n := n.unop.len) M c).choose
  naturality n l α := ConcreteCategory.hom_ext _ _ fun c =>
    (exists_isCone (U := U) (Y := Y) (n := l.unop.len) M _).choose_spec.eq
      (IsCone.map (exists_isCone (U := U) (Y := Y) (n := n.unop.len) M c).choose_spec α.unop)

private theorem isCone_toOver {n : ℕ} (c : Elt U Y n) :
    IsCone c ((toOver U M Y).app (op ⦋n⦌) c) :=
  (exists_isCone (U := U) (Y := Y) (n := n) M c).choose_spec

/-- The comparison of the elements of `U.familyPresheaf Y` with the overcategory. -/
private noncomputable def comparison : diagonalOver (elementsOver (U.familyPresheaf Y)) ⟶
    overcategoryBaseChange (M.ofDiagram U (𝟭 C)) (base Y) :=
  Over.homMk (pullback.lift (diagonalOver (elementsOver (U.familyPresheaf Y))).hom (toOver U M Y)
    (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun c =>
      (isCone_toOver U M Y (n := n.unop.len) c).projection.symm)) (pullback.lift_fst _ _ _)

/-- Over a vertex `x` the comparison is bijective. -/
private theorem existsUnique_toOver {n : ℕ} (x : (CategoryTheory.nerve C) _⦋0⦌)
    (s : (overAt U M Y) _⦋n⦌)
    (hs : (leftJoinExtensionsProjection (SSet.const (vertexAt U M Y))).app (op ⦋n⦌) s =
      (M.ofDiagram U (𝟭 C)).app (op ⦋n⦌)
        ((CategoryTheory.nerve C).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x)) :
    ∃! c : Elt U Y n, c ⋙ (Functor.Elements.π _).leftOp =
        (CategoryTheory.nerve C).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x ∧
      (toOver U M Y).app (op ⦋n⦌) c = s := by
  let x' : ComposableArrows C 0 := x
  let τ : ComposableArrows C n := x'.whiskerLeft (OrderHom.const (Fin (n + 1)) 0).monotone.functor
  let ι : Fin (n + 1) →o Fin (n + 2) := ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩
  have hcone : IsConeOver (ofComposableArrows U.equiv x')
      (ofComposableArrows U.equiv (ComposableArrows.mk₀ Y)) (M.equiv (n + 1) (toSimplex s)).1 := by
    constructor
    · rw [← δ_last_toSimplex] at hs
      have h := (M.equiv_map _ _ (SimplexCategory.δ (Fin.last (n + 1))) (toSimplex s)).symm.trans
        ((congrArg (fun t => (M.equiv n t).1) hs).trans (M.equiv_ofDiagram U (𝟭 C) τ))
      refine Eq.trans ?_ (h.trans (ofComposableArrows_whiskerLeft U.equiv U.equiv_id _ x'))
      congr 1
      ext i : 2
      exact (Fin.succAbove_last_apply i).symm
    · have h := (exists_toSimplex_eq_iff (toSimplex s)).1 ⟨s, rfl⟩
      exact (M.equiv_map _ _ _ _).symm.trans
        ((congrArg (fun t => (M.equiv 0 t).1) h).trans (M.equiv_ofDiagram U (𝟭 C) (base Y)))
  obtain ⟨f, hf⟩ := hcone.exists_hasConeFamily
  have hf' := (hcone.isCoherent_iff hf).1 (M.equiv (n + 1) (toSimplex s)).2
  let P := U.familyPresheaf Y ⋙ (evaluation _ _).obj (op ⦋n⦌)
  have key (z : ((U.familyPresheaf Y).obj (op (x'.obj 0))) _⦋n⦌) :
      (toOver U M Y).app (op ⦋n⦌) (PresheafElements.chain τ z) = s ↔ z.1 = f.toSimplexFamily := by
    obtain ⟨f₁, h₁, h₂⟩ := isCone_toOver U M Y (PresheafElements.chain τ z)
    have h₁ : f₁.toSimplexFamily = z.1 :=
      h₁.trans (congrArg Subtype.val (PresheafElements.chain_last (F := P) τ z))
    constructor
    · intro h
      rw [h] at h₂
      rw [← h₁]
      exact congrArg _ (HasConeFamily.unique (IsStrictCone.hasConeFamily (x := x') h₂) hf)
    · intro h
      obtain rfl : f₁ = f := ConeFamily.toSimplexFamily_injective (h₁.trans h)
      exact toSimplex_injective ((M.equiv (n + 1)).injective (Subtype.ext
        ((IsStrictCone.isConeOver (x := x') h₂).eq_of_hasConeFamily hcone
          (IsStrictCone.hasConeFamily (x := x') h₂) hf)))
  let z : ((U.familyPresheaf Y).obj (op (x'.obj 0))) _⦋n⦌ :=
    ⟨f.toSimplexFamily, f.isNormalized_toSimplexFamily_iff.2 hf'⟩
  refine ⟨PresheafElements.chain τ z, ⟨rfl, (key z).2 rfl⟩, ?_⟩
  rintro c ⟨hc, hc'⟩
  have hτ (τ' : ComposableArrows C n) (h : τ' = τ) (z' : P.obj (op (τ'.obj (Fin.last n)))) :
      ∃ z, PresheafElements.chain (F := P) τ z = PresheafElements.chain τ' z' := by
    subst h; exact ⟨z', rfl⟩
  obtain ⟨z', hz'⟩ := hτ _ hc (c.obj (Fin.last n)).unop.val
  obtain rfl := hz'.trans (PresheafElements.chain_eq c)
  exact congrArg (PresheafElements.chain (F := P) τ) (Subtype.ext ((key z').1 hc'))

/-- A map over `K` that is bijective over the constant simplices at `x` is an isomorphism on the
fibers over `x`. -/
private theorem isIso_vertexFiberMap {S T K : SSet.{u}} {p : S ⟶ K} {q : T ⟶ K} {t : S ⟶ T}
    (ht : t ≫ q = p) (x : K _⦋0⦌) (h : ∀ (n : ℕ) (e : T _⦋n⦌), q.app (op ⦋n⦌) e =
      K.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x → ∃! z : S _⦋n⦌, p.app (op ⦋n⦌) z =
        K.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x ∧ t.app (op ⦋n⦌) z = e) :
    IsIso (vertexFiberMap p q t ht (SSet.const x)) := by
  let v : (Δ[0] : SSet.{u}) ⟶ K := SSet.const x
  let f := vertexFiberMap p q t ht v
  have f₁ : f ≫ pullback.fst q v = pullback.fst p v ≫ t := pullback.lift_fst _ _ _
  have f₂ : f ≫ pullback.snd q v = pullback.snd p v := pullback.lift_snd _ _ _
  rw [NatTrans.isIso_iff_isIso_app]
  intro Δ
  induction Δ using Opposite.rec with | op Δ =>
  induction Δ using SimplexCategory.rec with | _ n =>
  obtain ⟨p₁, p₂, p₃⟩ := (Types.isPullback_iff _ _ _ _).1
    ((IsPullback.of_hasPullback p v).app (op ⦋n⦌))
  obtain ⟨q₁, q₂, -⟩ := (Types.isPullback_iff _ _ _ _).1
    ((IsPullback.of_hasPullback q v).app (op ⦋n⦌))
  have g₁ (a) : (pullback.fst q v).app (op ⦋n⦌) (f.app (op ⦋n⦌) a) =
      t.app (op ⦋n⦌) ((pullback.fst p v).app (op ⦋n⦌) a) :=
    ConcreteCategory.congr_hom (congrArg (fun k : Limits.pullback p v ⟶ T => k.app (op ⦋n⦌)) f₁) a
  have g₂ (a) : (pullback.snd q v).app (op ⦋n⦌) (f.app (op ⦋n⦌) a) =
      (pullback.snd p v).app (op ⦋n⦌) a :=
    ConcreteCategory.congr_hom
      (congrArg (fun k : Limits.pullback p v ⟶ Δ[0] => k.app (op ⦋n⦌)) f₂) a
  refine (isIso_iff_bijective _).2 ⟨fun a b hab => ?_, fun e => ?_⟩
  · have hab : f.app (op ⦋n⦌) a = f.app (op ⦋n⦌) b := hab
    refine p₂ a b ⟨?_, (g₂ a).symm.trans ((congrArg _ hab).trans (g₂ b))⟩
    exact (h n _ (ConcreteCategory.congr_hom q₁ (f.app (op ⦋n⦌) a))).unique
      ⟨ConcreteCategory.congr_hom p₁ a, (g₁ a).symm⟩
      ⟨ConcreteCategory.congr_hom p₁ b, (g₁ b).symm.trans (congrArg _ hab.symm)⟩
  · obtain ⟨z, ⟨hz, hz'⟩, -⟩ := h n _ (ConcreteCategory.congr_hom q₁ e)
    obtain ⟨a, ha, ha'⟩ := p₃ z ((pullback.snd q v).app (op ⦋n⦌) e) hz
    exact ⟨a, q₂ _ e ⟨(g₁ a).trans ((congrArg _ ha).trans hz'), (g₂ a).trans ha'⟩⟩

/-- The comparison with the overcategory is an equivalence after inverting any set of edges. -/
private theorem isEquivalenceAfterInverting_comparison [M.toSSet.Quasicategory]
    (W : Set ((Δ[1] : SSet.{u}) ⟶ CategoryTheory.nerve C)) :
    IsEquivalenceAfterInverting W (comparison U M Y) := by
  refine isEquivalenceAfterInverting_of_fibers _ ?_ (fun x =>
    simplicialGeometricWeakEquivalences_fiberToUndercategory_diagonalOver _
      (rightFibrations_elementsOver_hom _) x) fun x => ?_
  · exact rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip
      (rightFibrations_leftJoinExtensionsProjection _)
  · have : IsIso (vertexFiberMap (diagonalOver (elementsOver (U.familyPresheaf Y))).hom
        (overcategoryBaseChange (M.ofDiagram U (𝟭 C)) (base Y)).hom (comparison U M Y).left
          (Over.w (comparison U M Y)) (SSet.const x)) := by
      refine isIso_vertexFiberMap _ x fun n e he => ?_
      let θ := M.ofDiagram U (𝟭 C)
      let r := leftJoinExtensionsProjection (SSet.const (vertexAt U M Y) : (Δ[0] : SSet.{u}) ⟶ _)
      obtain ⟨p₁, p₂, -⟩ := (Types.isPullback_iff _ _ _ _).1
        ((IsPullback.of_hasPullback θ r).app (op ⦋n⦌))
      have he' : (pullback.fst θ r).app (op ⦋n⦌) e =
        (CategoryTheory.nerve C).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x := he
      have hs : r.app (op ⦋n⦌) ((pullback.snd θ r).app (op ⦋n⦌) e) = θ.app (op ⦋n⦌) _ :=
        (ConcreteCategory.congr_hom p₁ e).symm.trans (congrArg (θ.app (op ⦋n⦌)) he')
      have h₁ (c) : (pullback.fst θ r).app (op ⦋n⦌) ((comparison U M Y).left.app (op ⦋n⦌) c) =
          (diagonalOver (elementsOver (U.familyPresheaf Y))).hom.app (op ⦋n⦌) c :=
        ConcreteCategory.congr_hom (congrArg (fun k : _ ⟶ CategoryTheory.nerve C =>
          k.app (op ⦋n⦌)) (Over.w (comparison U M Y))) c
      have h₂ (c) : (pullback.snd θ r).app (op ⦋n⦌) ((comparison U M Y).left.app (op ⦋n⦌) c) =
          (toOver U M Y).app (op ⦋n⦌) c :=
        ConcreteCategory.congr_hom (congrArg (fun k : _ ⟶ overAt U M Y => k.app (op ⦋n⦌))
          (pullback.lift_snd _ _ _)) c
      refine (existsUnique_congr fun c => and_congr_right fun hc => ⟨fun h => ?_, fun h => ?_⟩).1
        (existsUnique_toOver U M Y x _ hs)
      · exact p₂ _ _ ⟨(h₁ c).trans (hc.trans he.symm), (h₂ c).trans h⟩
      · exact (h₂ c).symm.trans (congrArg _ h)
    exact Eq.mpr (congrArg (fun P : MorphismProperty SSet.{u} => P _)
      simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms)
      (MorphismProperty.of_isIso _ _)

/-- The unit of `Y` in the presheaf of normalized families in degree `0`. -/
private noncomputable def unitElement :
    (U.familyPresheaf Y ⋙ (evaluation _ _).obj (op ⦋0⦌)).Elementsᵒᵖ :=
  op (Functor.elementsMk _ (op Y)
    ⟨SimplexFamily.unit 0 (U.equiv (𝟙 Y)).1, SimplexFamily.isNormalized_unit (U.equiv (𝟙 Y)).2⟩)

/-- The unit of `Y` is a terminal object. -/
private noncomputable def isTerminalUnitElement : IsTerminal (unitElement U Y) := by
  have hc {X : C} (c : ((U.familyPresheaf Y).obj (op X)) _⦋0⦌) (f : X ⟶ Y)
      (h : (U.equiv f).1 = c.1 0 (𝟙 _)) :
      (U.familyPresheaf Y ⋙ (evaluation _ _).obj (op ⦋0⦌)).map f.op (unitElement U Y).unop.val =
        c := by
    refine Subtype.ext (funext₂ fun m α => ?_)
    cases m with
    | zero =>
      obtain rfl : α = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
      refine Eq.trans ?_ h
      exact (U.equiv_comp f (𝟙 Y)).symm.trans (by rw [Category.comp_id])
    | succ m =>
      refine (map_zero _).trans (c.2.eq_zero α fun hα => ?_).symm
      exact absurd (hα (Subsingleton.elim (α := Fin 1) (α.toOrderHom 0) (α.toOrderHom 1)))
        (by simp)
  let g (x : (U.familyPresheaf Y ⋙ (evaluation _ _).obj (op ⦋0⦌)).Elementsᵒᵖ) :
      ((U.familyPresheaf Y).obj x.unop.obj) _⦋0⦌ := x.unop.val
  let z (x : (U.familyPresheaf Y ⋙ (evaluation _ _).obj (op ⦋0⦌)).Elementsᵒᵖ) :
      {a : (D.Map x.unop.obj.unop Y).X 0 // (D.Map x.unop.obj.unop Y).d 0 (-1) a = 0} :=
    ⟨(g x).1 0 (𝟙 _), (g x).2.d_zero _⟩
  refine IsTerminal.ofUniqueHom (fun x => (Functor.Elements.homMk (U.equiv.symm (z x)).op
    (hc (g x) _ (congrArg Subtype.val (U.equiv.apply_symm_apply (z x))))).op) fun x f =>
      Quiver.Hom.unop_inj (Functor.Elements.hom_ext (Quiver.Hom.unop_inj
        (U.equiv.injective (Subtype.ext ?_))))
  have h : ((U.equiv (𝟙 Y)).1 |> fun z => D.comp (add_zero 0) z (U.equiv f.unop.hom.unop).1) =
      (g x).1 0 (𝟙 _) := congrArg (fun c : ((U.familyPresheaf Y).obj x.unop.obj) _⦋0⦌ =>
        c.1 0 (𝟙 _)) f.unop.map_val
  have e : (U.equiv f.unop.hom.unop).1 = (U.equiv (f.unop.hom.unop ≫ 𝟙 Y)).1 :=
    congrArg (fun l => (U.equiv l).1) (Category.comp_id f.unop.hom.unop).symm
  exact ((e.trans (U.equiv_comp f.unop.hom.unop (𝟙 Y))).trans h).trans
    (congrArg Subtype.val (U.equiv.apply_symm_apply (z x))).symm

/-- The maps from the vertex `Y` to all degrees of the elements of `U.familyPresheaf Y`. -/
private noncomputable def unitMap : (Functor.const SimplexCategoryᵒᵖ).obj
    (Over.mk (SSet.const (base Y) : (Δ[0] : SSet.{u}) ⟶ CategoryTheory.nerve C)) ⟶
      elementsOver (U.familyPresheaf Y) where
  app n := PresheafElements.vertexOver (unitElement U Y) ≫ (elementsOver (U.familyPresheaf Y)).map
    (SimplexCategory.const n.unop ⦋0⦌ 0).op
  naturality n l α := by
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (PresheafElements.vertexOver (unitElement U Y) ≫ ·)
      ((elementsOver (U.familyPresheaf Y)).map_comp (SimplexCategory.const n.unop ⦋0⦌ 0).op α)

private theorem toDiagonalOver_comparison : toDiagonalOver (unitMap U Y) ≫ comparison U M Y =
    toOvercategoryBaseChange (M.ofDiagram U (𝟭 C)) (base Y) := by
  let a : (Δ[0] : SSet.{u}) ⟶ (diagonalOver (elementsOver (U.familyPresheaf Y))).left :=
    (toDiagonalOver (unitMap U Y)).left
  let c₀ : Elt U Y 0 := SSet.yonedaEquiv a
  have key : IsCone c₀ (pointOvercategoryIdentity (vertexAt U M Y)) := by
    obtain ⟨f, hf⟩ := (ConeFamily.equiv (D.Map Y Y) 0).surjective
      ⟨SimplexFamily.unit 0 (U.equiv (𝟙 Y)).1,
        SimplexFamily.isNormalized_unit (U.equiv (𝟙 Y)).2⟩
    have hf : f.1.toSimplexFamily = SimplexFamily.unit 0 (U.equiv (𝟙 Y)).1 :=
      congrArg Subtype.val hf
    refine ⟨f.1, hf.trans (SimplexFamily.unit_pullback _
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)).symm, ?_⟩
    let e : ComposableArrows C 0 := base Y
    have hT : (M.equiv 1 (toSimplex (pointOvercategoryIdentity (vertexAt U M Y)))).1 =
        ofComposableArrows U.equiv
          (e.whiskerLeft (OrderHom.const (Fin 2) (0 : Fin 1)).monotone.functor) := by
      rw [toSimplex_pointOvercategoryIdentity]
      refine (M.equiv_map _ _ _ _).trans ((congrArg (D.pullback _)
        (M.equiv_ofDiagram U (𝟭 C) (base Y))).trans ?_)
      exact (ofComposableArrows_whiskerLeft U.equiv U.equiv_id _ e).symm
    rw [hT]
    constructor
    · refine family_ext rfl fun J a b q hJ =>
        absurd hJ.2.2.1 (by rw [Subsingleton.elim (α := Fin 1) a b]; exact lt_irrefl _)
    · intro I a m hI
      obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : m = 0 := by
        have h₁ := hI.nonneg
        have h₂ := hI.2.2.2.2
        have h₃ := card_le_univ I
        rw [Fintype.card_fin] at h₃
        lia
      have hI' : I = cone (n := 0) (𝟙 ⦋0⦌ : ⦋0⦌ ⟶ ⦋0⦌).toOrderHom := by
        rw [hI.eq_pair]; decide
      have h₁ : f.1 I (isCone_of_hasEnds hI) = (U.equiv (𝟙 Y)).1 := by
        have h := congrFun₂ hf 0 (𝟙 _)
        rw [f.1.toSimplexFamily_of_injective (α := 𝟙 ⦋0⦌)
          (fun a b _ => Subsingleton.elim (α := Fin 1) a b), ← hI'] at h
        rw [← f.1.coeff_of]
        exact (one_smul ℤ _).symm.trans h
      rw [ofComposableArrows_pair, h₁]
      have h₂ : (e.whiskerLeft (OrderHom.const (Fin 2) (0 : Fin 1)).monotone.functor).map
        (homOfLE hI.2.2.1.le) = 𝟙 Y := e.map_id 0
      have h₃ : (c₀ ⋙ (Functor.Elements.π _).leftOp).map (homOfLE (Fin.le_last 0)) = 𝟙 Y :=
        (c₀ ⋙ (Functor.Elements.π _).leftOp).map_id 0
      rw [h₂, h₃]
      exact congrArg (fun z => (⟨Y, Y, z⟩ : Σ X Y : C, (D.Map X Y).X 0))
        (U.precomp_id_apply Y Y _).symm
  have h : (toOver U M Y).app (op ⦋0⦌) c₀ = pointOvercategoryIdentity (vertexAt U M Y) :=
    (isCone_toOver U M Y c₀).eq key
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · exact (Over.w (toDiagonalOver (unitMap U Y) ≫ comparison U M Y)).trans
      (Over.w (toOvercategoryBaseChange (M.ofDiagram U (𝟭 C)) (base Y))).symm
  · refine Eq.trans (b := a ≫ toOver U M Y) ?_ (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
    · exact congrArg (a ≫ ·) (pullback.lift_snd _ _ _)
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      exact h

/-- The vertex `Y` is equivalent to the base change of its overcategory, after inverting a set of
morphisms `W`, if constant families are equivalent to all families after inverting `W`. -/
theorem isEquivalenceAfterInverting_toOvercategoryBaseChange [M.toSSet.Quasicategory]
    {W : Set ((Δ[1] : SSet.{u}) ⟶ CategoryTheory.nerve C)}
    (h : ∀ n : ℕ, IsEquivalenceAfterInverting W
      ((elementsOver (U.familyPresheaf Y)).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)) :
    IsEquivalenceAfterInverting W
      (toOvercategoryBaseChange (M.ofDiagram U (𝟭 C)) (nerveEquiv.symm Y)) := by
  change IsEquivalenceAfterInverting W
    (toOvercategoryBaseChange (M.ofDiagram U (𝟭 C)) (base Y))
  rw [← toDiagonalOver_comparison]
  refine (isEquivalenceAfterInverting_toDiagonalOver _ fun n => ?_).comp
    (isEquivalenceAfterInverting_comparison U M Y W)
  exact (PresheafElements.isEquivalenceAfterInverting_vertexOver (isTerminalUnitElement U Y) W).comp
    (h n.unop.len)

end HigherAlgebra.DGCategory
