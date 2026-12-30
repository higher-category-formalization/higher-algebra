module

public import HigherAlgebra.SimplicialSet.Translation
import all HigherAlgebra.SimplicialSet.Translation
public import HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
import all HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerBisimplicialDiagonal
import HigherToposTheory.Chapter1.GeometricKanComparison

/-!
# The homotopy colimit of translations

Higher Algebra, Lemma 1.3.4.13 (September 18, 2017, pp. 112–113).
On the diagonal of the bisimplicial diagram, restriction to the left block is a
weak equivalence by 1.3.4.12. The right block gives the original augmentation.
A homotopy between the two restrictions identifies the actual comparison map.
For the ordinary colimit, repeating the first vertex of the right block connects
any pair of representatives with the same suffix through the simplicial operators.
-/

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open SSet HigherToposTheory
open LeanFormalizations.Quasicategories
  (toKanHomotopyCategory map_eq_of_homotopy_of_inverts_anodyneExtensions
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions)
open BisimplicialDiagonal HomotopicalAlgebra
open scoped Simplicial CategoryTheory.Prod MonoidalCategory

universe u

public section

namespace HigherAlgebra.SimplicialSet

open AugmentedSimplexCategory

noncomputable section

variable (X : SSet.{u})

/-- The simplicial diagram of translations. Its structure maps act on the prefix. -/
@[expose] def translationDiagram : Diagram.{u} where
  obj d := (translation d.unop.len).obj X
  map {d e} f :=
    { app n := ↾fun a ↦ simplicialJoinBifunctor.map
        (stdSimplex.map f.unop ×ₘ 𝟙 (stdSimplex.obj n.unop)) ≫ a
      naturality := by
        intro k l g
        exact ((translationComparison X).map f).left.naturality g }
  map_id := by
    intro d
    exact (translationComparison X ⋙ Arrow.leftFunc).map_id d
  map_comp := by
    intro d e k f g
    exact (translationComparison X ⋙ Arrow.leftFunc).map_comp f g

private def suffixLeg (m : ℕ) : (translation m).obj X ⟶ X where
  app d := ↾fun a ↦ SSet.yonedaEquiv (simplicialJoinInr Δ[m] (stdSimplex.obj d.unop) ≫ a)
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro a
    change simplicialJoin (Δ[m] : SSet.{u}) (stdSimplex.obj d.unop) ⟶ X at a
    change SSet.yonedaEquiv (simplicialJoinInr Δ[m] (stdSimplex.obj e.unop) ≫
      simplicialJoinBifunctor.map (𝟙 Δ[m] ×ₘ stdSimplex.map f.unop) ≫ a) =
        X.map f (SSet.yonedaEquiv (simplicialJoinInr Δ[m] (stdSimplex.obj d.unop) ≫ a))
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
    exact (SSet.yonedaEquiv_naturality f.unop _).symm

/-- The cocone of restrictions to the entire right block of each joined simplex. -/
def translationCocone : Cocone (translationDiagram X) where
  pt := X
  ι :=
    { app d := suffixLeg X d.unop.len
      naturality := by
        intro d e f
        apply NatTrans.ext
        funext k
        apply ConcreteCategory.hom_ext
        intro a
        change simplicialJoin (stdSimplex.obj d.unop) (stdSimplex.obj k.unop) ⟶ X at a
        change SSet.yonedaEquiv (simplicialJoinInr (stdSimplex.obj e.unop)
          (stdSimplex.obj k.unop) ≫ simplicialJoinBifunctor.map
            (stdSimplex.map f.unop ×ₘ 𝟙 (stdSimplex.obj k.unop)) ≫ a) =
          SSet.yonedaEquiv (simplicialJoinInr (stdSimplex.obj d.unop) (stdSimplex.obj k.unop) ≫ a)
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp] }

/-- The canonical map from the ordinary colimit of the translation diagram to the target. -/
def translationColimitMap : colimit (translationDiagram X) ⟶ X :=
  colimit.desc _ (translationCocone X)

private def prefixMap : diagonal.obj (translationDiagram X) ⟶ X where
  app d := ↾fun a ↦ SSet.yonedaEquiv (simplicialJoinInl (stdSimplex.obj d.unop)
    (stdSimplex.obj d.unop) ≫ a)
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro a
    change simplicialJoin (stdSimplex.obj d.unop) (stdSimplex.obj d.unop) ⟶ X at a
    change SSet.yonedaEquiv (simplicialJoinInl (stdSimplex.obj e.unop) (stdSimplex.obj e.unop) ≫
        simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.map f.unop) ≫
          simplicialJoinBifunctor.map (stdSimplex.map f.unop ×ₘ 𝟙 _) ≫ a) =
      X.map f (SSet.yonedaEquiv
        (simplicialJoinInl (stdSimplex.obj d.unop) (stdSimplex.obj d.unop) ≫ a))
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, ← Category.assoc,
      simplicialJoinInl_naturality, Category.assoc]
    exact (SSet.yonedaEquiv_naturality f.unop _).symm

private def discreteDiagonalIso :
    diagonal.obj (translationComparison X ⋙ Arrow.rightFunc) ≅ X :=
  NatIso.ofComponents (fun d ↦ (SSet.yonedaEquiv (X := X) (n := d.unop)).toIso) (by
    intro d e f
    apply ConcreteCategory.hom_ext
    intro a
    exact (SSet.yonedaEquiv_naturality f.unop a).symm)

private theorem prefix_weak : simplicialGeometricWeakEquivalences (prefixMap X) := by
  let q : translationDiagram X ⟶ translationComparison X ⋙ Arrow.rightFunc :=
    { app d := ((translationComparison X).obj d).hom
      naturality := fun _ _ f ↦ ((translationComparison X).map f).w }
  have h : simplicialGeometricWeakEquivalences (diagonal.map q) := by
    let := kanQuillenModelCategory.{u}
    exact (HomotopicalAlgebra.weakEquivalence_iff _).1
      (WeakExponentialLimit.Dugger.bisimplicialDiagonal_map_weakEquivalence q
        fun m ↦ (HomotopicalAlgebra.weakEquivalence_iff _).2
          (weakEquivalence_translationRestriction m.unop.len X))
  have hi := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp h
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mpr
  change IsIso (toKanHomotopyCategory.map (diagonal.map q ≫ (discreteDiagonalIso X).hom))
  rw [CategoryTheory.Functor.map_comp]
  infer_instance

private abbrev blocks (d : SimplexCategory) := tensorObjOf d d

private def selectBlock {d : SimplexCategory} (β : d ⟶ ⦋1⦌) : d ⟶ blocks d :=
  SimplexCategory.Hom.mk
    ⟨fun i ↦ if β.toOrderHom i = 0 then (inl' d d).toOrderHom i else (inr' d d).toOrderHom i,
     fun i j hij ↦ by
       have h := β.toOrderHom.monotone hij
       dsimp only
       split_ifs with hi hj hj
       · exact (inl' d d).toOrderHom.monotone hij
       · apply Fin.le_def.mpr
         rw [inl'_eval, inr'_eval]
         simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
         omega
       · rw [hj] at h
         exact False.elim (hi (le_antisymm h (Fin.zero_le _)))
       · exact (inr' d d).toOrderHom.monotone hij⟩

private lemma selectBlock_naturality {d e : SimplexCategory} (f : d ⟶ e) (β : e ⟶ ⦋1⦌) :
    selectBlock (f ≫ β) ≫ tensorHomOf f f = f ≫ selectBlock β := by
  have hL : inl' d d ≫ tensorHomOf f f = f ≫ inl' e e :=
    inl_comp_tensorHom (x₁ := .of d) (x₂ := .of d) (y₁ := .of e) (y₂ := .of e) f f
  have hR : inr' d d ≫ tensorHomOf f f = f ≫ inr' e e :=
    inr_comp_tensorHom (x₁ := .of d) (x₂ := .of d) (y₁ := .of e) (y₂ := .of e) f f
  ext i : 3
  change (tensorHomOf f f).toOrderHom ((selectBlock (f ≫ β)).toOrderHom i) =
    (selectBlock β).toOrderHom (f.toOrderHom i)
  simp only [selectBlock, SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk]
  change (tensorHomOf f f).toOrderHom (if β.toOrderHom (f.toOrderHom i) = 0 then _ else _) = _
  split_ifs
  · exact congrArg (fun k ↦ k.toOrderHom i) hL
  · exact congrArg (fun k ↦ k.toOrderHom i) hR

private def prism {d : SimplexCategory} (β : d ⟶ ⦋1⦌) :
    (stdSimplex.obj d : SSet.{u}) ⟶ simplicialJoin (stdSimplex.obj d) (stdSimplex.obj d) :=
  stdSimplex.map (selectBlock β) ≫ (simplicialJoinStdIso d.len d.len).inv

private theorem prism_naturality {d e : SimplexCategory} (f : d ⟶ e) (β : e ⟶ ⦋1⦌) :
    prism.{u} (f ≫ β) ≫ simplicialJoinBifunctor.map (stdSimplex.map f ×ₘ stdSimplex.map f) =
      stdSimplex.map f ≫ prism β := by
  obtain ⟨m⟩ := d
  obtain ⟨n⟩ := e
  rw [← cancel_mono (simplicialJoinStdIso n n).hom]
  simp only [prism, Category.assoc, simplicialJoinStdIso_naturality, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, ← CategoryTheory.Functor.map_comp, selectBlock_naturality]

private def blockHomotopy : diagonal.obj (translationDiagram X) ⊗ Δ[1] ⟶ X where
  app d := ↾fun z ↦ SSet.yonedaEquiv (prism (stdSimplex.objEquiv z.2) ≫ z.1)
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    change simplicialJoin (stdSimplex.obj d.unop) (stdSimplex.obj d.unop) ⟶ X at a
    change SSet.yonedaEquiv (prism (f.unop ≫ stdSimplex.objEquiv b) ≫
        simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.map f.unop) ≫
        simplicialJoinBifunctor.map (stdSimplex.map f.unop ×ₘ 𝟙 _) ≫ a) =
      X.map f (SSet.yonedaEquiv (prism (stdSimplex.objEquiv b) ≫ a))
    rw [← Category.assoc (simplicialJoinBifunctor.map _), ← simplicialJoinBifunctor.map_comp]
    have h : (𝟙 (stdSimplex.obj e.unop : SSet.{u}) ×ₘ stdSimplex.map f.unop) ≫
        (stdSimplex.map f.unop ×ₘ 𝟙 (stdSimplex.obj d.unop)) =
        (stdSimplex.map f.unop ×ₘ stdSimplex.map f.unop) := by
      ext <;> simp
    rw [h, ← Category.assoc, prism_naturality, Category.assoc]
    exact (SSet.yonedaEquiv_naturality f.unop _).symm

private theorem block_zero : ι₀ ≫ blockHomotopy X = prefixMap X := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  obtain ⟨⟨m⟩⟩ := d
  let β := stdSimplex.objEquiv ((ι₀.app (op ⦋m⦌) a).2)
  have hz : ∀ i, β.toOrderHom i = 0 := ι₀_app_snd_apply a
  have hs : selectBlock β = inl' ⦋m⦌ ⦋m⦌ := by
    ext i : 3
    simp only [selectBlock, SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk, hz, ite_true]
  change simplicialJoin (Δ[m] : SSet.{u}) Δ[m] ⟶ X at a
  change SSet.yonedaEquiv (prism β ≫ a) = SSet.yonedaEquiv (simplicialJoinInl Δ[m] Δ[m] ≫ a)
  apply congrArg SSet.yonedaEquiv
  apply congrArg (· ≫ a)
  rw [← cancel_mono (simplicialJoinStdIso m m).hom, prism, hs, Category.assoc]
  change _ ≫ (simplicialJoinStdIso m m).inv ≫ (simplicialJoinStdIso m m).hom = _
  rw [Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]

private theorem block_one :
    ι₁ ≫ blockHomotopy X = augmentation (translationDiagram X) ≫ translationColimitMap X := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  obtain ⟨⟨m⟩⟩ := d
  let β := stdSimplex.objEquiv ((ι₁.app (op ⦋m⦌) a).2)
  have ho : ∀ i, β.toOrderHom i = 1 := ι₁_app_snd_apply a
  have hs : selectBlock β = inr' ⦋m⦌ ⦋m⦌ := by
    ext i : 3
    simp only [selectBlock, SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk, ho, one_ne_zero,
      ite_false]
  change simplicialJoin (Δ[m] : SSet.{u}) Δ[m] ⟶ X at a
  change SSet.yonedaEquiv (prism β ≫ a) =
    ((colimit.ι (translationDiagram X) (op ⦋m⦌) ≫ translationColimitMap X).app (op ⦋m⦌)) a
  erw [translationColimitMap, colimit.ι_desc]
  change SSet.yonedaEquiv (prism β ≫ a) = SSet.yonedaEquiv (simplicialJoinInr Δ[m] Δ[m] ≫ a)
  apply congrArg SSet.yonedaEquiv
  apply congrArg (· ≫ a)
  rw [← cancel_mono (simplicialJoinStdIso m m).hom, prism, hs, Category.assoc]
  change _ ≫ (simplicialJoinStdIso m m).inv ≫ (simplicialJoinStdIso m m).hom = _
  rw [Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]

/-- The actual diagonal augmentation to the target is a geometric weak equivalence. -/
theorem weakEquivalence_translationDiagonal :
    simplicialGeometricWeakEquivalences
      (augmentation (translationDiagram X) ≫ translationColimitMap X) := by
  let H : SSet.Homotopy (prefixMap X)
      (augmentation (translationDiagram X) ≫ translationColimitMap X) :=
    { h := blockHomotopy X
      h₀ := block_zero X
      h₁ := block_one X
      rel := by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        rintro ⟨x, _⟩
        exact x.property.elim }
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    ← map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
      (fun _ _ _ ha ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions ha) H]
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp
    (prefix_weak X)

/-- The homotopy-colimit comparison followed by the diagonal suffix is the original
map on the projective resolution followed by the canonical suffix map. -/
theorem translationHomotopyColimit_fac :
    gamma (translationDiagram X) ≫
        toKanHomotopyCategory.map (augmentation (translationDiagram X) ≫ translationColimitMap X) =
      toKanHomotopyCategory.map (colimMap (projectiveResolutionTo (translationDiagram X)) ≫
        translationColimitMap X) := by
  let F := translationDiagram X
  have hq : diagonal.map (projectiveResolutionTo F) ≫ augmentation F =
      augmentation (projectiveResolution F) ≫ colimMap (projectiveResolutionTo F) := by
    apply NatTrans.ext
    funext d
    exact (congrArg (fun t ↦ t.app d) (ι_colimMap (projectiveResolutionTo F) d)).symm
  have hl := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp
    (realizationToColimit_projectiveResolution_weak F)
  rw [← cancel_epi (toKanHomotopyCategory.map (realizationToColimit (projectiveResolution F))),
    ← Category.assoc, gamma_fac, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, realizationToDiagonal, realizationIso_natural]
  simp only [realizationToColimit, Category.assoc]
  rw [← Category.assoc (diagonal.map _), hq, Category.assoc]

/-- Higher Algebra 1.3.4.13. The canonical augmentation from the projective
homotopy colimit of translations is invertible in the Kan homotopy category. -/
theorem isIso_translationHomotopyColimit :
    IsIso (toKanHomotopyCategory.map
      (colimMap (projectiveResolutionTo (translationDiagram X)) ≫ translationColimitMap X)) := by
  have h := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp
    (weakEquivalence_translationDiagonal X)
  have := isIso_gamma (translationDiagram X)
  rw [← translationHomotopyColimit_fac]
  infer_instance

/- For fixed suffix length, repeat its first vertex. This gives a section on sets
of simplices. A second copy of the first vertex connects any prefix to this
section in the indexing diagram. The section need not commute with faces. -/

private abbrev pairObj (a b : SimplexCategory) := tensorObjOf a b

private def repeatFirst (m : ℕ) (d : SimplexCategory) :
    pairObj ⦋m + 1⦌ d ⟶ pairObj ⦋m⦌ d :=
  SimplexCategory.Hom.mk
    ⟨fun i ↦ ⟨min i.val (m + 1) + (i.val - (m + 2)), by
      change min i.val (m + 1) + (i.val - (m + 2)) < m + d.len + 1 + 1
      have hi : i.val < m + 1 + d.len + 1 + 1 := i.isLt
      omega⟩, fun i j h ↦ Fin.le_def.mpr (by
        have := Fin.le_def.mp h
        dsimp only
        omega)⟩

private def doubleStart (d : SimplexCategory) : pairObj ⦋0⦌ d ⟶ d :=
  SimplexCategory.Hom.mk
    ⟨fun i ↦ ⟨i.val - 1, by
      have hi : i.val < 0 + d.len + 1 + 1 := i.isLt
      omega⟩, fun i j h ↦ Fin.le_def.mpr (Nat.sub_le_sub_right (Fin.le_def.mp h) 1)⟩

private def seed (d : SimplexCategory) : simplicialJoin (Δ[0] : SSet.{u}) (stdSimplex.obj d) ⟶
    stdSimplex.obj d :=
  (simplicialJoinStdIso 0 d.len).hom ≫ stdSimplex.map (doubleStart d)

private def extendPrefix (m : ℕ) (d : SimplexCategory) :
    simplicialJoin (Δ[m + 1] : SSet.{u}) (stdSimplex.obj d) ⟶
      simplicialJoin Δ[m] (stdSimplex.obj d) :=
  (simplicialJoinStdIso (m + 1) d.len).hom ≫ stdSimplex.map (repeatFirst m d) ≫
    (simplicialJoinStdIso m d.len).inv

private def old (m : ℕ) : ⦋m⦌ ⟶ ⦋m + 1⦌ := SimplexCategory.Hom.mk (Fin.castSuccOrderEmb.toOrderHom)
private def added (m : ℕ) : ⦋0⦌ ⟶ ⦋m + 1⦌ := SimplexCategory.const _ _ (Fin.last _)

variable {X}

private lemma seed_snd (d : SimplexCategory) :
    simplicialJoinInr (Δ[0] : SSet.{u}) (stdSimplex.obj d) ≫ seed d = 𝟙 _ := by
  obtain ⟨n⟩ := d
  have h : inr' ⦋0⦌ ⦋n⦌ ≫ doubleStart ⦋n⦌ = 𝟙 _ := by
    ext i : 3
    change (doubleStart ⦋n⦌).toOrderHom ((inr' ⦋0⦌ ⦋n⦌).toOrderHom i) = i
    apply Fin.ext
    rw [inr'_eval]
    change 0 + 1 + i.val - 1 = i.val
    omega
  rw [seed, ← Category.assoc, simplicialJoinStdIso_inr, ← CategoryTheory.Functor.map_comp, h,
    CategoryTheory.Functor.map_id]

private lemma left_cut (m : ℕ) (d : SimplexCategory) :
    tensorHomOf (old m) (𝟙 d) ≫ repeatFirst m d = 𝟙 _ := by
  apply tensorObj_hom_ext (x := .of ⦋m⦌) (y := .of d) (z := .of (pairObj ⦋m⦌ d))
  · change inl' ⦋m⦌ d ≫ tensorHomOf (old m) (𝟙 d) ≫ repeatFirst m d = inl' ⦋m⦌ d ≫ 𝟙 _
    erw [← Category.assoc, inl_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋m + 1⦌)
      (x₂ := .of d) (y₂ := .of d) (old m) (𝟙 d), Category.comp_id]
    ext i : 3
    change (repeatFirst m d).toOrderHom
      ((inl' ⦋m + 1⦌ d).toOrderHom ((old m).toOrderHom i)) = _
    rw [inl'_eval, inl'_eval]
    apply Fin.ext
    change min i.val (m + 1) + (i.val - (m + 2)) = i.val
    have hi : i.val < m + 1 := i.isLt
    omega
  · change inr' ⦋m⦌ d ≫ tensorHomOf (old m) (𝟙 d) ≫ repeatFirst m d = inr' ⦋m⦌ d ≫ 𝟙 _
    erw [← Category.assoc, inr_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋m + 1⦌)
      (x₂ := .of d) (y₂ := .of d) (old m) (𝟙 d), Category.comp_id, Category.id_comp]
    ext i : 3
    change (repeatFirst m d).toOrderHom ((inr' ⦋m + 1⦌ d).toOrderHom i) = _
    rw [inr'_eval, inr'_eval]
    apply Fin.ext
    change min (m + 1 + 1 + i.val) (m + 1) + (m + 1 + 1 + i.val - (m + 2)) = m + 1 + i.val
    omega

private lemma right_cut (m : ℕ) (d : SimplexCategory) :
    tensorHomOf (added m) (𝟙 d) ≫ repeatFirst m d = doubleStart d ≫ inr' ⦋m⦌ d := by
  apply tensorObj_hom_ext (x := .of ⦋0⦌) (y := .of d) (z := .of (pairObj ⦋m⦌ d))
  · change inl' ⦋0⦌ d ≫ tensorHomOf (added m) (𝟙 d) ≫ repeatFirst m d =
      inl' ⦋0⦌ d ≫ doubleStart d ≫ inr' ⦋m⦌ d
    erw [← Category.assoc, inl_comp_tensorHom (x₁ := .of ⦋0⦌) (y₁ := .of ⦋m + 1⦌)
      (x₂ := .of d) (y₂ := .of d) (added m) (𝟙 d)]
    ext i : 3
    change (repeatFirst m d).toOrderHom ((inl' ⦋m + 1⦌ d).toOrderHom ((added m).toOrderHom i)) =
      (inr' ⦋m⦌ d).toOrderHom ((doubleStart d).toOrderHom ((inl' ⦋0⦌ d).toOrderHom i))
    rw [inl'_eval, inr'_eval, inl'_eval]
    apply Fin.ext
    change min (m + 1) (m + 1) + (m + 1 - (m + 2)) = m + 1 + (i.val - 1)
    have hi : i.val < 0 + 1 := i.isLt
    omega
  · change inr' ⦋0⦌ d ≫ tensorHomOf (added m) (𝟙 d) ≫ repeatFirst m d =
      inr' ⦋0⦌ d ≫ doubleStart d ≫ inr' ⦋m⦌ d
    erw [← Category.assoc, inr_comp_tensorHom (x₁ := .of ⦋0⦌) (y₁ := .of ⦋m + 1⦌)
      (x₂ := .of d) (y₂ := .of d) (added m) (𝟙 d), Category.id_comp]
    ext i : 3
    change (repeatFirst m d).toOrderHom ((inr' ⦋m + 1⦌ d).toOrderHom i) =
      (inr' ⦋m⦌ d).toOrderHom ((doubleStart d).toOrderHom ((inr' ⦋0⦌ d).toOrderHom i))
    rw [inr'_eval, inr'_eval, inr'_eval]
    apply Fin.ext
    change min (m + 1 + 1 + i.val) (m + 1) + (m + 1 + 1 + i.val - (m + 2)) =
      m + 1 + (0 + 1 + i.val - 1)
    omega

private lemma extend_left (m n : ℕ) :
    simplicialJoinBifunctor.map (stdSimplex.map (old m) ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫
      extendPrefix m ⦋n⦌ = 𝟙 _ := by
  have h := simplicialJoinStdIso_naturality.{u} (old m) (𝟙 ⦋n⦌)
  rw [CategoryTheory.Functor.map_id] at h
  rw [extendPrefix, ← Category.assoc, h, Category.assoc, ← Category.assoc (stdSimplex.map _),
    ← CategoryTheory.Functor.map_comp, left_cut, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.hom_inv_id]

private lemma extend_last (m n : ℕ) :
    simplicialJoinBifunctor.map (stdSimplex.map (added m) ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫
      extendPrefix m ⦋n⦌ = seed ⦋n⦌ ≫ simplicialJoinInr Δ[m] Δ[n] := by
  have h := simplicialJoinStdIso_naturality.{u} (added m) (𝟙 ⦋n⦌)
  rw [CategoryTheory.Functor.map_id] at h
  rw [← cancel_mono (simplicialJoinStdIso m n).hom, extendPrefix, seed,
    Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← Category.assoc, h, Category.assoc, ← CategoryTheory.Functor.map_comp, right_cut,
    CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, simplicialJoinStdIso_inr]

private lemma cone_eq (c : Cocone (translationDiagram X)) {m n : ℕ}
    (a : simplicialJoin (Δ[m] : SSet.{u}) Δ[n] ⟶ X) :
    (c.ι.app (op ⦋m⦌)).app (op ⦋n⦌) a =
      (c.ι.app (op ⦋0⦌)).app (op ⦋n⦌) (seed ⦋n⦌ ≫ simplicialJoinInr Δ[m] Δ[n] ≫ a) := by
  have hw {k : ℕ} (f : ⦋k⦌ ⟶ ⦋m + 1⦌) :
      (c.ι.app (op ⦋m + 1⦌)).app (op ⦋n⦌) (extendPrefix m ⦋n⦌ ≫ a) =
        (c.ι.app (op ⦋k⦌)).app (op ⦋n⦌)
          (simplicialJoinBifunctor.map (stdSimplex.map f ×ₘ 𝟙 Δ[n]) ≫ extendPrefix m ⦋n⦌ ≫ a) :=
    (congrArg (fun g : (translation (m + 1)).obj X ⟶ c.pt ↦
      g.app (op ⦋n⦌) (extendPrefix m ⦋n⦌ ≫ a)) (c.w f.op)).symm
  have h := (hw (old m)).symm.trans (hw (added m))
  have hl : simplicialJoinBifunctor.map (stdSimplex.map (old m) ×ₘ 𝟙 Δ[n]) ≫
      extendPrefix m ⦋n⦌ ≫ a = a := by rw [← Category.assoc, extend_left, Category.id_comp]
  have hr : simplicialJoinBifunctor.map (stdSimplex.map (added m) ×ₘ 𝟙 Δ[n]) ≫
      extendPrefix m ⦋n⦌ ≫ a = seed ⦋n⦌ ≫ simplicialJoinInr Δ[m] Δ[n] ≫ a := by
    rw [← Category.assoc, extend_last, Category.assoc]
  exact (congrArg (fun b : simplicialJoin Δ[m] Δ[n] ⟶ X ↦
    (c.ι.app (op ⦋m⦌)).app (op ⦋n⦌) b) hl.symm).trans
      (h.trans (congrArg (fun b : simplicialJoin Δ[0] Δ[n] ⟶ X ↦
        (c.ι.app (op ⦋0⦌)).app (op ⦋n⦌) b) hr))

private def value (c : Cocone (translationDiagram X)) (d : SimplexCategory) (x : X.obj (op d)) :
    c.pt.obj (op d) :=
  (c.ι.app (op ⦋0⦌)).app (op d) (seed d ≫ SSet.yonedaEquiv.symm x)

private lemma value_eq (c : Cocone (translationDiagram X)) (d : SimplexCategory)
    (a : simplicialJoin (Δ[0] : SSet.{u}) (stdSimplex.obj d) ⟶ X) :
    value c d (SSet.yonedaEquiv (simplicialJoinInr Δ[0] (stdSimplex.obj d) ≫ a)) =
      (c.ι.app (op ⦋0⦌)).app (op d) a := by
  obtain ⟨n⟩ := d
  rw [value, Equiv.symm_apply_apply]
  exact (cone_eq c a).symm

private def descend (c : Cocone (translationDiagram X)) : X ⟶ c.pt where
  app d := ↾fun x ↦ value c d.unop x
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro x
    let a : simplicialJoin (Δ[0] : SSet.{u}) (stdSimplex.obj d.unop) ⟶ X :=
      seed d.unop ≫ (SSet.yonedaEquiv (X := X) (n := d.unop)).symm x
    let b := simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ stdSimplex.map f.unop) ≫ a
    change value c e.unop (X.map f x) = c.pt.map f
      ((c.ι.app (op ⦋0⦌)).app d a)
    have hx : SSet.yonedaEquiv (simplicialJoinInr Δ[0] (stdSimplex.obj e.unop) ≫ b) =
        X.map f x := by
      unfold b
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
      dsimp only [a]
      rw [← Category.assoc (simplicialJoinInr _ _), seed_snd, Category.id_comp,
        ← SSet.yonedaEquiv_naturality f.unop, Equiv.apply_symm_apply]
      rfl
    rw [← hx, value_eq]
    exact (c.ι.app (op ⦋0⦌)).naturality_apply f a

variable (X)

/-- The canonical suffix cocone is also an ordinary colimit in simplicial sets. -/
def translationIsColimit : IsColimit (translationCocone X) where
  desc := descend
  fac c m := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    obtain ⟨⟨m⟩⟩ := m
    obtain ⟨⟨n⟩⟩ := d
    change simplicialJoin (Δ[m] : SSet.{u}) Δ[n] ⟶ X at a
    change value c ⦋n⦌ (SSet.yonedaEquiv (simplicialJoinInr Δ[m] Δ[n] ≫ a)) = _
    rw [value, Equiv.symm_apply_apply]
    exact (cone_eq c a).symm
  uniq c f hf := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    let a : simplicialJoin (Δ[0] : SSet.{u}) (stdSimplex.obj d.unop) ⟶ X :=
      seed d.unop ≫ (SSet.yonedaEquiv (X := X) (n := d.unop)).symm x
    have h := congrArg (fun g : (translation 0).obj X ⟶ c.pt ↦ g.app d a) (hf (op ⦋0⦌))
    change f.app d (SSet.yonedaEquiv (simplicialJoinInr Δ[0] (stdSimplex.obj d.unop) ≫
      seed d.unop ≫ SSet.yonedaEquiv.symm x)) = _ at h
    rw [← Category.assoc, seed_snd, Category.id_comp, Equiv.apply_symm_apply] at h
    exact h

/-- In each degree the canonical comparison reads the suffix via Yoneda. -/
theorem translationColimitMap_app (m n : ℕ) (a : simplicialJoin (Δ[m] : SSet.{u}) Δ[n] ⟶ X) :
    (translationColimitMap X).app (op ⦋n⦌)
        ((colimit.ι (translationDiagram X) (op ⦋m⦌)).app (op ⦋n⦌) a) =
      SSet.yonedaEquiv (simplicialJoinInr Δ[m] Δ[n] ≫ a) := by
  change ((colimit.ι (translationDiagram X) (op ⦋m⦌) ≫ translationColimitMap X).app (op ⦋n⦌)) a = _
  erw [translationColimitMap, colimit.ι_desc]
  rfl

/-- The ordinary colimit map is already an isomorphism before localization. -/
theorem isIso_translationColimitMap : IsIso (translationColimitMap X) := by
  exact ((colimit.isColimit (translationDiagram X)).nonempty_isColimit_iff_isIso_desc
    (t := translationCocone X)).mp
    ⟨translationIsColimit X⟩

end

end HigherAlgebra.SimplicialSet
