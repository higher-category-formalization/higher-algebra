module

public import HigherAlgebra.Nerve.IntegerSpine
public import HigherAlgebra.Stable.CompletenessCriterion
public import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.HomExactness
import HigherAlgebra.Stable.SuspensionLoopClass
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter5.KappaCofinalUndercategoryMap
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter6.SliceCounitSquares

/-!
# Maps between diagrams indexed by the integers

Let `F` and `G` be diagrams in a quasicategory `C` indexed by the integers. Maps `F n ⟶ G n` that
commute with the maps `F n ⟶ F (n + 1)` and `G n ⟶ G (n + 1)` in the homotopy category are the
values of a map `F ⟶ G`, because the inclusion of the spine of the integers is inner anodyne.

When `C` is stable, we give a criterion for all maps from the constant diagram on `z` to a diagram
`R` to be zero. In terms of the sequence of groups `Hom(w, R n)`, for `w` equal to `z` or `z[1]`, it
says that the limit and the first derived limit are zero.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (IsZero exists_edge_of_homotopyCategory_hom
  leftCylinderEndpoint)
open HigherToposTheory.WeakExponentialLimit (constantDiagrams)
open HigherAlgebra.Nerve HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge functionSpaceVertexEquiv)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

section Edges

omit [C.Quasicategory] in
/-- The map from a term of a diagram to itself is the identity. -/
theorem homMk_towerEdge_refl (y : ((ihom intNerve.{u}).obj C) _⦋0⦌) (n : ℤ) :
    homMk (towerEdge y (le_refl n)) = 𝟙 _ := by
  rw [← SSet.HomotopyCategory.homMk_id]
  congr 1
  have h : intEdge.{u} (le_refl n) = Edge.id (intVertex n) := Edge.ext
    (congrArg Edge.edge (nerve.edgeMk_id (ULift.up.{u} n)) :)
  rw [towerEdge, h, Edge.map_id]
  rfl

omit [C.Quasicategory] in
/-- The maps of a diagram are compatible with composition. -/
theorem homMk_towerEdge_comp (y : ((ihom intNerve.{u}).obj C) _⦋0⦌) {l m n : ℤ} (h : l ≤ m)
    (h' : m ≤ n) : homMk (towerEdge y h) ≫ homMk (towerEdge y h') =
      homMk (towerEdge y (h.trans h')) := by
  have t : (intEdge.{u} h).CompStruct (intEdge h') (intEdge (h.trans h')) :=
    ((nerve.nonempty_compStruct_iff (homOfLE (ULift.up_le.{u, 0}.2 h))
      (homOfLE (ULift.up_le.{u, 0}.2 h')) (homOfLE (ULift.up_le.{u, 0}.2 (h.trans h')))).2
        (Subsingleton.elim _ _)).some
  exact SSet.HomotopyCategory.homMk_comp_homMk (t.map _)

end Edges

section Existence

variable {F G : intNerve.{u} ⟶ C}

/-- Compatible maps between two diagrams, as a homotopy on the spine. -/
private theorem exists_cylinder
    (f : ∀ n, Edge (F.app (op ⦋0⦌) (intVertex n)) (G.app (op ⦋0⦌) (intVertex n)))
    (hf : ∀ n, homMk ((intEdge (Int.le_add_one (le_refl n))).map F) ≫ homMk (f (n + 1)) =
      homMk (f n) ≫ homMk ((intEdge (Int.le_add_one (le_refl n))).map G)) :
    ∃ H : (intSpine.{u} : SSet.{u}) ⊗ Δ[1] ⟶ C, SSet.ι₀ ≫ H = intSpine.ι ≫ F ∧
      SSet.ι₁ ≫ H = intSpine.ι ≫ G ∧ ∀ n, leftCylinderEndpoint 0 Δ[1] ≫
        intSpineEdge n ▷ Δ[1] ≫ H = SSet.yonedaEquiv.symm (f n).edge := by
  choose Q hQ using fun n ↦ SliceClassification.exists_square_of_comp_eq _ _ _ _ (hf n)
  let E (n : ℤ) : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    curry ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ Q n)
  have side (i : Fin 2) (n : ℤ) {v : (Δ[0] : SSet.{u}) ⟶ Δ[1]}
      (hv : v = SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) : v ≫ E n =
        curry (fst _ _ ≫ leftCylinderEndpoint i Δ[1] ≫ Q n) := by
    subst hv
    dsimp only [E]
    rw [← curry_natural_left, ← Category.assoc, ← Category.assoc]
    congr 2
  have he (n : ℤ) : SSet.stdSimplex.δ (0 : Fin 2) ≫ E n =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ E (n + 1) := by
    rw [side 1 n SSet.stdSimplex.δ_zero_eq_const, side 0 (n + 1) SSet.stdSimplex.δ_one_eq_const]
    exact congrArg (fun q ↦ curry (fst _ _ ≫ q)) ((hQ n).bottom.symm.trans (hQ (n + 1)).top)
  obtain ⟨Φ, hΦ⟩ := exists_intSpineEdge_comp_eq E he
  let H : (intSpine.{u} : SSet.{u}) ⊗ Δ[1] ⟶ C := (β_ _ _).hom ≫ uncurry Φ
  have hH (n) : intSpineEdge n ▷ Δ[1] ≫ H = Q n := by
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
      ← uncurry_natural_left, hΦ]
    dsimp only [E]
    rw [uncurry_curry, ← Category.assoc]
    simp
  refine ⟨H, intSpine_hom_ext fun n ↦ ?_, intSpine_hom_ext fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc, hH, intSpineEdge_ι_assoc]
    exact (hQ n).left.symm.trans (yonedaEquiv_symm_edge_map _ _)
  · rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hH, intSpineEdge_ι_assoc]
    exact (hQ n).right.symm.trans (yonedaEquiv_symm_edge_map _ _)
  · rw [hH]
    exact (hQ n).top.symm

/-- Let `F` and `G` be diagrams indexed by the integers. Maps `F n ⟶ G n` that commute in the
homotopy category with the maps from `n` to `n + 1` are the values of a map `F ⟶ G`. -/
theorem exists_functionSpaceEdgeValue_intVertex_eq
    (f : ∀ n, Edge (F.app (op ⦋0⦌) (intVertex n)) (G.app (op ⦋0⦌) (intVertex n)))
    (hf : ∀ n, homMk ((intEdge (Int.le_add_one (le_refl n))).map F) ≫ homMk (f (n + 1)) =
      homMk (f n) ≫ homMk ((intEdge (Int.le_add_one (le_refl n))).map G)) :
    ∃ h : Edge (functionSpaceVertexEquiv intNerve C F) (functionSpaceVertexEquiv intNerve C G),
      ∀ n, functionSpaceEdgeValue h (intVertex n) = f n := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_cylinder f hf
  have hr : trivialKanFibrations ((pre intSpine.{u}.ι).app C) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact innerAnodyneExtensions_intSpine_ι.rlp_pre
  obtain ⟨e, he⟩ := exists_edge_eq (curry H)
  have hv (i : Fin 2) (g : intNerve.{u} ⟶ C)
      (hg : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H = intSpine.ι ≫ g) :
      (curry H).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) =
        ((pre intSpine.{u}.ι).app C).app (op ⦋0⦌) (functionSpaceVertexEquiv intNerve C g) := by
    rw [SSet.functionSpaceVertexEquiv_pre, ← Equiv.symm_apply_eq,
      LocalEquivalences.functionSpaceVertexEquiv_symm_app, uncurry_curry, hg]
  obtain ⟨h, hh⟩ := exists_edge_lift_of_trivialKanFibrations hr _ _
    (e.ofEq (hv 0 F h₀) (hv 1 G h₁))
  refine ⟨h, fun n ↦ Edge.ext ?_⟩
  apply SSet.yonedaEquiv.symm.injective
  let t : (intSpine.{u} : SSet.{u}) _⦋0⦌ :=
    (intSpineEdge n).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
  have ht : intSpine.ι.app (op ⦋0⦌) t = intVertex n := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app (intSpineEdge_ι.{u} n) (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.symm 0)
    refine this.trans (intVertex_ext ?_)
    rw [level_intArrow, level_intVertex]
    rfl
  have h₂ : SSet.yonedaEquiv.symm h.edge ≫ (pre intSpine.{u}.ι).app C = curry H := by
    rw [← he, SSet.yonedaEquiv_symm_comp, hh]
    rfl
  rw [← hH n, functionSpaceEdgeValue_edge, ← SSet.yonedaEquiv_symm_comp, ← ht,
    ← pre_app_comp_evalAtVertex, ← Category.assoc, h₂, comp_evalAtVertex, uncurry_curry,
    ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.const_comp, t]

omit [C.Quasicategory] in
private theorem homMk_ofEq {a b a' b' : C _⦋0⦌} (e : Edge a b) (ha : a = a') (hb : b = b') :
    homMk (e.ofEq ha hb) = eqToHom (congrArg mk ha.symm) ≫ homMk e ≫ eqToHom (congrArg mk hb) := by
  subst ha hb
  exact (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)

omit [C.Quasicategory] in
private theorem const_app_intVertex (x : C _⦋0⦌) (n : ℤ) :
    (SSet.const x : intNerve.{u} ⟶ C).app (op ⦋0⦌) (intVertex n) = x := by simp

omit [C.Quasicategory] in
/-- The maps of a constant diagram are identities. -/
private theorem homMk_intEdge_map_const (x : C _⦋0⦌) {m n : ℤ} (h : m ≤ n) :
    homMk ((intEdge h).map (SSet.const x)) =
      eqToHom (congrArg mk ((const_app_intVertex x m).trans (const_app_intVertex x n).symm)) := by
  have key {a b : C _⦋0⦌} (e : Edge a b) (ha : a = x) (hb : b = x)
      (he : SSet.yonedaEquiv.symm e.edge = SSet.const x) :
      homMk e = eqToHom (congrArg mk (ha.trans hb.symm)) := by
    subst ha hb
    rw [show e = Edge.id _ from Edge.ext (SSet.yonedaEquiv.symm.injective
      (he.trans (yonedaEquiv_symm_id_edge _).symm)), SSet.HomotopyCategory.homMk_id]
    rfl
  exact key _ (const_app_intVertex x m) (const_app_intVertex x n)
    ((yonedaEquiv_symm_edge_map _ _).trans (SSet.comp_const _ _))

private theorem exists_edge_const {x : C _⦋0⦌} (p : ∀ n, Edge x (F.app (op ⦋0⦌) (intVertex n)))
    (hp : ∀ n, homMk (p n) ≫ homMk ((intEdge (Int.le_add_one (le_refl n))).map F) =
      homMk (p (n + 1))) :
    ∃ h : Edge (functionSpaceVertexEquiv intNerve C (SSet.const x))
        (functionSpaceVertexEquiv intNerve C F),
      ∀ n, (functionSpaceEdgeValue h (intVertex n)).edge = (p n).edge := by
  obtain ⟨h, hh⟩ := exists_functionSpaceEdgeValue_intVertex_eq (F := SSet.const x) (G := F)
    (fun n ↦ (p n).ofEq (const_app_intVertex x n).symm rfl) fun n ↦ by
      rw [homMk_ofEq, homMk_ofEq, homMk_intEdge_map_const, ← hp n]
      simp
  exact ⟨h, fun n ↦ congrArg Edge.edge (hh n)⟩

/-- Let `y` be a diagram indexed by the integers. Maps `x ⟶ y n` that are compatible in the
homotopy category with the maps `y n ⟶ y (n + 1)` are the values of a map from the constant diagram
on `x` to `y`. -/
theorem exists_edge_constantDiagrams {x : C _⦋0⦌} {y : ((ihom intNerve.{u}).obj C) _⦋0⦌}
    (p : ∀ n, Edge x (towerValue y n))
    (hp : ∀ n, homMk (p n) ≫ homMk (towerEdge y (Int.le_add_one (le_refl n))) =
      homMk (p (n + 1))) :
    ∃ h : Edge ((constantDiagrams intNerve C).app (op ⦋0⦌) x) y,
      ∀ n, (h.map (evalAtVertex (intVertex n) C)).edge = (p n).edge := by
  obtain ⟨h, hh⟩ := exists_edge_const p hp
  exact ⟨h.ofEq (constantDiagrams_app _ x).symm (Equiv.apply_symm_apply _ y), fun n ↦
    (functionSpaceEdgeValue_edge h _).symm.trans (hh n)⟩

end Existence

section Values

variable {F G H : intNerve.{u} ⟶ C}

/-- The value at `n` of a map of diagrams in the homotopy category. -/
private noncomputable def value (n : ℤ) (φ : mk (functionSpaceVertexEquiv intNerve C F) ⟶
    mk (functionSpaceVertexEquiv intNerve C G)) :
    mk (F.app (op ⦋0⦌) (intVertex n)) ⟶ mk (G.app (op ⦋0⦌) (intVertex n)) :=
  homMk (functionSpaceEdgeValue (exists_edge_of_homotopyCategory_hom φ).choose (intVertex n))

private theorem value_homMk (n : ℤ)
    (h : Edge (functionSpaceVertexEquiv intNerve C F) (functionSpaceVertexEquiv intNerve C G)) :
    value n (homMk h) = homMk (functionSpaceEdgeValue h (intVertex n)) :=
  homMk_functionSpaceEdgeValue_eq (exists_edge_of_homotopyCategory_hom (homMk h)).choose_spec _

omit [C.Quasicategory] in
private theorem functionSpaceEdgeValue_eq_ofEq (n : ℤ)
    (h : Edge (functionSpaceVertexEquiv intNerve C F) (functionSpaceVertexEquiv intNerve C G)) :
    functionSpaceEdgeValue h (intVertex n) = (h.map (evalAtVertex (intVertex n) C)).ofEq
      (evalAtVertex_app_functionSpaceVertexEquiv F _)
      (evalAtVertex_app_functionSpaceVertexEquiv G _) :=
  Edge.ext (functionSpaceEdgeValue_edge _ _)

/-- The value at `n` of a diagram, as a value of the evaluation functor. -/
private noncomputable def evalIso (F : intNerve.{u} ⟶ C) (n : ℤ) :
    (SSet.mapHomotopyCategory (evalAtVertex (intVertex n) C)).obj
      (mk (functionSpaceVertexEquiv intNerve C F)) ≅ mk (F.app (op ⦋0⦌) (intVertex n)) :=
  eqToIso (congrArg mk (evalAtVertex_app_functionSpaceVertexEquiv F _))

private theorem value_eq (n : ℤ) (φ : mk (functionSpaceVertexEquiv intNerve C F) ⟶
    mk (functionSpaceVertexEquiv intNerve C G)) :
    value n φ = (evalIso F n).inv ≫
      (SSet.mapHomotopyCategory (evalAtVertex (intVertex n) C)).map φ ≫ (evalIso G n).hom := by
  obtain ⟨h, rfl⟩ : ∃ h : Edge (functionSpaceVertexEquiv intNerve C F)
      (functionSpaceVertexEquiv intNerve C G), homMk h = φ :=
    exists_edge_of_homotopyCategory_hom φ
  rw [value_homMk, functionSpaceEdgeValue_eq_ofEq]
  exact homMk_ofEq _ _ _

private theorem value_comp (n : ℤ) (φ : mk (functionSpaceVertexEquiv intNerve C F) ⟶
    mk (functionSpaceVertexEquiv intNerve C G)) (ψ : mk (functionSpaceVertexEquiv intNerve C G) ⟶
      mk (functionSpaceVertexEquiv intNerve C H)) : value n (φ ≫ ψ) = value n φ ≫ value n ψ := by
  simp only [value_eq, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

private theorem value_id (n : ℤ) :
    value n (𝟙 (mk (functionSpaceVertexEquiv intNerve C F))) = 𝟙 _ := by
  rw [value_eq]
  exact (congrArg (fun φ ↦ (evalIso F n).inv ≫ φ ≫ (evalIso F n).hom)
    (CategoryTheory.Functor.map_id _ _)).trans
      ((congrArg _ (Category.id_comp _)).trans (evalIso F n).inv_hom_id)

/-- The step maps of a diagram. -/
private noncomputable def step (F : intNerve.{u} ⟶ C) (n : ℤ) :
    mk (F.app (op ⦋0⦌) (intVertex n)) ⟶ mk (F.app (op ⦋0⦌) (intVertex (n + 1))) :=
  homMk ((intEdge (Int.le_add_one (le_refl n))).map F)

private theorem step_value (n : ℤ) (φ : mk (functionSpaceVertexEquiv intNerve C F) ⟶
    mk (functionSpaceVertexEquiv intNerve C G)) :
    step F n ≫ value (n + 1) φ = value n φ ≫ step G n :=
  functionSpaceEdgeValue_naturality _ _

private theorem isIso_of_forall_value (φ : mk (functionSpaceVertexEquiv intNerve C F) ⟶
    mk (functionSpaceVertexEquiv intNerve C G)) (h : ∀ n, IsIso (value n φ)) : IsIso φ := by
  refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff _).2 fun k ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n, intVertex n = k := ⟨_, intVertex_level k⟩
  have := h n
  rw [value_eq] at this
  have h' := (isIso_comp_left_iff _ _).1 this
  exact (isIso_comp_right_iff _ (evalIso G n).hom).1 h'

/-- The values of a fiber sequence of diagrams. -/
private theorem hasFiberSequence_value (hC : IsStable C)
    {f : Edge (functionSpaceVertexEquiv intNerve C F) (functionSpaceVertexEquiv intNerve C G)}
    {g : Edge (functionSpaceVertexEquiv intNerve C G) (functionSpaceVertexEquiv intNerve C H)}
    (h : HasFiberSequence f g) (n : ℤ) :
    HasFiberSequence (functionSpaceEdgeValue f (intVertex n))
      (functionSpaceEdgeValue g (intVertex n)) := by
  have key {a x b a' x' b' : C _⦋0⦌} {f : Edge a x} {g : Edge x b} (h : HasFiberSequence f g)
      (ha : a = a') (hx : x = x') (hb : b = b') :
      HasFiberSequence (f.ofEq ha hx) (g.ofEq hx hb) := by
    subst ha hx hb
    exact h
  rw [functionSpaceEdgeValue_eq_ofEq, functionSpaceEdgeValue_eq_ofEq]
  exact key (h.map (isExact_evalAtVertex hC (intVertex n))) _ _ _

/-- The suspension of a constant diagram is constant. -/
private theorem isSuspension_const (hC : IsStable C) {z z' : C _⦋0⦌} (h : IsSuspension z z') :
    IsSuspension (functionSpaceVertexEquiv intNerve C (SSet.const z))
      (functionSpaceVertexEquiv intNerve C (SSet.const z')) := by
  have key (k : intNerve.{u} _⦋0⦌) := constantDiagrams_comp_evalAtVertex (C := C) k
  have hF : IsExact (constantDiagrams intNerve C) := by
    refine ⟨fun x hx ↦ (isZero_functionSpace_iff hC _).2 fun k ↦ ?_, fun σ hσ ↦
      ⟨(isZero_functionSpace_iff hC _).2 fun k ↦ ?_,
        (isPullbackSquare_functionSpace_iff hC _).2 fun k ↦ ?_⟩⟩
    · change IsZero C ((constantDiagrams intNerve C ≫ evalAtVertex k C).app (op ⦋0⦌) x)
      rwa [key]
    · change IsZero C ((σ ≫ constantDiagrams intNerve C ≫ evalAtVertex k C).app (op ⦋0⦌) _)
      rw [key, Category.comp_id]
      exact hσ.1
    · rw [Category.assoc, key, Category.comp_id]
      exact hσ.2
  rw [← constVertex, ← constVertex, ← constantDiagrams_app, ← constantDiagrams_app]
  exact h.map hC (hC.functorCategory _) hF

/-- The theorem below for a diagram given as a map. -/
private theorem subsingleton_const_hom [Preadditive C.HomotopyCategory] (hC : IsStable C)
    (R : intNerve.{u} ⟶ C)
    (h₀ : ∀ (w : C _⦋0⦌) (a : ∀ n, mk w ⟶ mk (R.app (op ⦋0⦌) (intVertex n))),
      (∀ n, a n ≫ step R n = a (n + 1)) → ∀ n, a n = 0)
    (h₁ : ∀ (w : C _⦋0⦌) (d : ∀ n, mk w ⟶ mk (R.app (op ⦋0⦌) (intVertex (n + 1)))),
      ∃ a : ∀ n, mk w ⟶ mk (R.app (op ⦋0⦌) (intVertex n)),
        ∀ n, a (n + 1) = a n ≫ step R n + d n) (z : C _⦋0⦌) :
    Subsingleton (mk (functionSpaceVertexEquiv intNerve C (SSet.const z)) ⟶
      mk (functionSpaceVertexEquiv intNerve C R)) := by
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hE := hC.functorCategory intNerve.{u}
  obtain ⟨-, ⟨_⟩⟩ := hE.hasFiniteProducts_and_nonempty_preadditive
  have hc (w : C _⦋0⦌) (n : ℤ) := congrArg mk (const_app_intVertex w n)
  have hstep (w : C _⦋0⦌) (n : ℤ) : step (SSet.const w) n = eqToHom ((hc w n).trans
      (hc w (n + 1)).symm) := homMk_intEdge_map_const w _
  suffices h : ∀ α : mk (functionSpaceVertexEquiv intNerve C (SSet.const z)) ⟶
      mk (functionSpaceVertexEquiv intNerve C R), α = 0 from ⟨fun α β ↦ (h α).trans (h β).symm⟩
  intro α
  obtain ⟨e, rfl⟩ : ∃ e : Edge (functionSpaceVertexEquiv intNerve C (SSet.const z))
      (functionSpaceVertexEquiv intNerve C R), homMk e = α :=
    exists_edge_of_homotopyCategory_hom α
  obtain ⟨b, j, hj⟩ := hE.exists_hasFiberSequence_right e
  obtain ⟨c, k, hk, hs⟩ := hj.exists_rotate hE
  obtain ⟨B, rfl⟩ := (functionSpaceVertexEquiv intNerve C).surjective b
  obtain ⟨K, rfl⟩ := (functionSpaceVertexEquiv intNerve C).surjective c
  obtain ⟨z', hz'⟩ := hC.exists_isSuspension z
  obtain ⟨i⟩ := hs.nonempty_iso_right hE (isSuspension_const hC hz') (Iso.refl _)
  have hje (n : ℤ) : value n (homMk e) = 0 := by
    have := h₀ z (fun n ↦ eqToHom (hc z n).symm ≫ value n (homMk e)) (fun n ↦ by
      rw [Category.assoc, ← step_value, hstep]
      simp) n
    rwa [← cancel_epi (eqToHom (hc z n).symm), Limits.comp_zero]
  have hjk (n : ℤ) : value n (homMk j) ≫ value n (homMk k) = 0 := by
    exact (congrArg₂ (· ≫ ·) (value_homMk n j) (value_homMk n k)).trans
      (hasFiberSequence_value hC hk n).comp_eq_zero
  -- The values of `j` have left inverses.
  have hx (n : ℤ) : ∃ x : mk (B.app (op ⦋0⦌) (intVertex n)) ⟶ mk (R.app (op ⦋0⦌) (intVertex n)),
      value n (homMk j) ≫ x = 𝟙 _ := by
    rw [value_homMk]
    refine (hasFiberSequence_value hC hj n).exists_eq_comp hC ?_
    rw [← value_homMk, hje, Limits.zero_comp]
  choose x hx using hx
  let D (n : ℤ) : mk (B.app (op ⦋0⦌) (intVertex n)) ⟶ mk z' :=
    value n (homMk k) ≫ value n i.hom ≫ eqToHom (hc z' n)
  have hD (n : ℤ) : step B n ≫ D (n + 1) = D n := by
    dsimp only [D]
    rw [← Category.assoc, step_value, Category.assoc, ← Category.assoc (step K n), step_value,
      Category.assoc, hstep]
    simp
  have hjD (n : ℤ) : value n (homMk j) ≫ D n = 0 := by
    dsimp only [D]
    rw [← Category.assoc, hjk, Limits.zero_comp]
  -- The failure of the left inverses to be compatible factors through the constant diagram.
  have hχ (n : ℤ) : ∃ χ : mk z' ⟶ mk (R.app (op ⦋0⦌) (intVertex (n + 1))),
      D n ≫ χ = step B n ≫ x (n + 1) - x n ≫ step R n := by
    have h₂ : value n (homMk j) ≫ (step B n ≫ x (n + 1) - x n ≫ step R n) = 0 := by
      rw [Preadditive.comp_sub, ← Category.assoc, ← step_value, Category.assoc, hx,
        ← Category.assoc, hx, Category.comp_id, Category.id_comp, sub_self]
    rw [value_homMk] at h₂
    obtain ⟨χ, h₃⟩ := (hasFiberSequence_value hC hk n).exists_eq_comp hC h₂
    refine ⟨eqToHom (hc z' n).symm ≫ value n i.inv ≫ χ, ?_⟩
    have h₄ : value n i.hom ≫ value n i.inv = 𝟙 _ := by
      rw [← value_comp, i.hom_inv_id, value_id]
    dsimp only [D]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (value n i.hom), h₄, Category.id_comp, value_homMk]
    exact h₃
  choose χ hχ using hχ
  obtain ⟨a, ha⟩ := h₁ z' fun n ↦ -χ n
  have hf (n : ℤ) : ∃ f : Edge (B.app (op ⦋0⦌) (intVertex n)) (R.app (op ⦋0⦌) (intVertex n)),
      homMk f = x n + D n ≫ a n :=
    exists_edge_of_homotopyCategory_hom (x n + D n ≫ a n)
  choose f hf using hf
  obtain ⟨g, hg⟩ := exists_functionSpaceEdgeValue_intVertex_eq f fun n ↦ by
    change step B n ≫ _ = _ ≫ step R n
    rw [hf, hf, Preadditive.comp_add, ← Category.assoc, hD, ha, Preadditive.comp_add,
      Preadditive.comp_neg, hχ, Preadditive.add_comp]
    simp only [Category.assoc]
    abel
  have : IsIso (homMk j ≫ homMk g) := by
    refine isIso_of_forall_value _ fun n ↦ ?_
    have : value n (homMk j ≫ homMk g) = 𝟙 _ := by
      rw [value_comp, value_homMk n g, hg, hf, Preadditive.comp_add, hx, ← Category.assoc, hjD,
        Limits.zero_comp, add_zero]
    rw [this]
    infer_instance
  rw [← cancel_mono (homMk j ≫ homMk g), ← Category.assoc, hj.comp_eq_zero, Limits.zero_comp,
    Limits.zero_comp]

/-- Let `r` be a diagram in a stable quasicategory indexed by the integers. Suppose that for each
object `w` a compatible family of maps `w ⟶ r n` is zero, and that for each family of maps
`d n : w ⟶ r (n + 1)` there are maps `a n : w ⟶ r n` such that `a (n + 1)` is the sum of `d n` and
of the composite of `a n` with `r n ⟶ r (n + 1)`. Then there is only one map from a constant diagram
to `r` in the homotopy category. -/
theorem subsingleton_constantDiagrams_hom [Preadditive C.HomotopyCategory] (hC : IsStable C)
    {r : ((ihom intNerve.{u}).obj C) _⦋0⦌}
    (h₀ : ∀ (w : C _⦋0⦌) (a : ∀ n, mk w ⟶ mk (towerValue r n)),
      (∀ n, a n ≫ homMk (towerEdge r (Int.le_add_one (le_refl n))) = a (n + 1)) → ∀ n, a n = 0)
    (h₁ : ∀ (w : C _⦋0⦌) (d : ∀ n, mk w ⟶ mk (towerValue r (n + 1))),
      ∃ a : ∀ n, mk w ⟶ mk (towerValue r n),
        ∀ n, a (n + 1) = a n ≫ homMk (towerEdge r (Int.le_add_one (le_refl n))) + d n)
    (z : C _⦋0⦌) : Subsingleton (mk ((constantDiagrams intNerve C).app (op ⦋0⦌) z) ⟶ mk r) := by
  have h := subsingleton_const_hom hC ((functionSpaceVertexEquiv intNerve C).symm r) h₀ h₁ z
  rwa [Equiv.apply_symm_apply, ← constVertex, ← constantDiagrams_app] at h

end Values

end HigherAlgebra.Stable
