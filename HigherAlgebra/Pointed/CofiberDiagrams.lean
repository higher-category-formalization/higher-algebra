module

public import HigherAlgebra.Nerve.SmallNerveProducts
public import HigherAlgebra.Pointed.CofiberSequences
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherAlgebra.Pointed.CofiberChoices
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter7.CompactGlobalSectionsMate
-- The comparison of edges with the same underlying simplex, `homMk_eq_of_edge_eq`, is not public.
import all HigherAlgebra.Limits.KanExtensionHomotopies
-- The map of `simplicialHomotopyOfCylinder` has no public description, so its definition is
-- unfolded.
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Diagrams of cofiber sequences

Let `J` be a category. A map from the nerve of `J × (Fin 2 × Fin 2)` to a pointed quasicategory `C`
is a diagram of squares in `C`. The square at an object `a` of `J` is `squareInclusion a ≫ B`. We
assume that every arrow of `C` has a cofiber, and we consider the diagrams whose squares are cofiber
sequences.

* Every diagram of arrows is the diagram of the top edges of a diagram of cofiber sequences. The
  square at one object can be prescribed (`exists_cofiberDiagram`).
* Every transformation between the top edges of two diagrams of cofiber sequences extends to a
  transformation of the diagrams. In the homotopy category, its components on the square at `a` are
  determined by the transformation of the top edge at `a` (`exists_homotopy_cofiberDiagram`).

A diagram of cofiber sequences is the same as a map from the nerve of `J` to the simplicial set of
cofiber sequences. The map from this simplicial set to the simplicial set of arrows is a trivial Kan
fibration, so it has the lifting property for the inclusion of one vertex into the nerve of `J`, and
for the inclusion of the two ends into a cylinder.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open HigherAlgebra.Nerve HigherAlgebra.Quasicategory
open CartesianMonoidalCategory (lift fst lift_fst_assoc)
open HigherAlgebra.Quasicategories (exists_edge_eq)
open HigherToposTheory.PresheafToposCotensors (curry_app_vertex)
open HigherToposTheory.CompactGlobalSectionsMate
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open LeanFormalizations.Quasicategories (IsPointed simplicialHomotopyOfCylinder)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Pointed

variable {J : Type} [SmallCategory J] {C : SSet.{u}}

variable (J) in
/-- A family of arrows in the order of the factors that the internal hom needs. -/
private noncomputable def arrowShape :
    (Δ[1] : SSet.{u}) ⊗ smallNerve.{u} J ≅ smallNerve.{u} (J × Fin 2) :=
  β_ _ _ ≪≫ cylinderIso J

variable (J) in
/-- A family of squares in the order of the factors that the internal hom needs. -/
private noncomputable def squareShape :
    ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ smallNerve.{u} J ≅ smallNerve.{u} (J × (Fin 2 × Fin 2)) :=
  whiskerRightIso squareIso _ ≪≫ β_ _ _ ≪≫ smallNerveProdIso _ _

private theorem ι₀_squareShape : ι₀ ▷ _ ≫ (squareShape.{u} J).hom =
    (arrowShape J).hom ≫ smallNerveMap (topInclusion J) := rfl

private theorem lift_squareShape (a : J) :
    lift (𝟙 _) (SSet.const (nerveVertex (AsSmall.up.obj a))) ≫ (squareShape.{u} J).hom =
      squareInclusion a := rfl

private theorem lift_arrowShape (a : J) :
    lift (𝟙 _) (SSet.const (nerveVertex (AsSmall.up.obj a))) ≫ (arrowShape.{u} J).hom =
      SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map (cylinderArrow a))).edge :=
  lift_const_cylinderIso_hom a

private theorem curry_topEdge {K : SSet.{u}} {L : K ⟶ (cofiberSequences C : SSet.{u})}
    {R : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ K ⟶ C} (h : L ≫ (cofiberSequences C).ι = curry R) :
    L ≫ topEdge C = curry (ι₀ ▷ K ≫ R) := by
  rw [topEdge, reassoc_of% h]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_pre_app, uncurry_curry]

/-- A diagram of cofiber sequences as a map to the simplicial set of cofiber sequences. -/
private theorem exists_family {B : smallNerve.{u} (J × (Fin 2 × Fin 2)) ⟶ C}
    (hB : ∀ a, IsCofiberSequence (squareInclusion a ≫ B)) :
    ∃ L : smallNerve.{u} J ⟶ (cofiberSequences C : SSet.{u}),
      L ≫ (cofiberSequences C).ι = curry ((squareShape J).hom ≫ B) :=
  ⟨liftFunctors (R := IsCofiberSequence) _ fun b ↦ by
    obtain ⟨a, rfl⟩ := nerveVertex_surjective b
    rw [curry_app_vertex, Equiv.symm_apply_apply]
    exact hB (ULift.down a), liftFunctors_ι (R := IsCofiberSequence) _ _⟩

/-- Let `E` be a diagram of arrows, and let `σ` be a cofiber sequence whose top edge is the arrow at
`a`. Then there is a diagram of cofiber sequences with the top edges `E` and the square `σ` at `a`.
-/
theorem exists_cofiberDiagram [C.Quasicategory] (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f) (E : smallNerve.{u} (J × Fin 2) ⟶ C) (a : J)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsCofiberSequence σ)
    (hE : ι₀ ≫ σ =
      SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map (cylinderArrow a))).edge ≫ E) :
    ∃ B : smallNerve.{u} (J × (Fin 2 × Fin 2)) ⟶ C, smallNerveMap (topInclusion J) ≫ B = E ∧
      (∀ b, IsCofiberSequence (squareInclusion b ≫ B)) ∧ squareInclusion a ≫ B = σ := by
  have ht := trivialKanFibrations_topEdge hC h
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  let i : (Δ[0] : SSet.{u}) ⟶ smallNerve.{u} J := SSet.const (nerveVertex (AsSmall.up.obj a))
  have hi : Mono i := SSet.stdSimplex.isTerminalObj₀.mono_from i
  have := ht i hi
  let s : (Δ[0] : SSet.{u}) ⟶ (cofiberSequences C : SSet.{u}) :=
    liftFunctors (R := IsCofiberSequence) (curry (fst _ _ ≫ σ)) fun b ↦ by
      rw [curry_app_vertex, Equiv.symm_apply_apply]
      exact hσ
  have sq : CommSq s i (topEdge C) (curry ((arrowShape J).hom ≫ E)) := ⟨by
    rw [curry_topEdge (liftFunctors_ι (R := IsCofiberSequence) _ _), ← curry_natural_left]
    refine congrArg curry ?_
    change fst _ _ ≫ ι₀ ≫ σ = fst _ _ ≫ (lift (𝟙 _) (SSet.const _) ≫ (arrowShape J).hom) ≫ E
    rw [lift_arrowShape, hE]⟩
  have hB (b : J) : squareInclusion b ≫ (squareShape J).inv ≫
      uncurry (sq.lift ≫ (cofiberSequences C).ι) = (functionSpaceVertexEquiv _ C).symm
        (sq.lift.app _ (nerveVertex (AsSmall.up.obj b))).1 := by
    rw [Equiv.eq_symm_apply, ← lift_squareShape, Category.assoc, Iso.hom_inv_id_assoc,
      ← curry_app_vertex, curry_uncurry]
    rfl
  refine ⟨(squareShape J).inv ≫ uncurry (sq.lift ≫ (cofiberSequences C).ι), ?_, fun b ↦ ?_, ?_⟩
  · rw [← cancel_epi (arrowShape J).hom, ← Category.assoc, ← ι₀_squareShape, Category.assoc,
      Iso.hom_inv_id_assoc, ← curry_injective.eq_iff,
      ← curry_topEdge (curry_uncurry (sq.lift ≫ (cofiberSequences C).ι)).symm, sq.fac_right]
  · rw [hB]
    exact (mem_fullSubcategory_obj_zero _ _).1 (sq.lift.app _ _).2
  · rw [← lift_squareShape, Category.assoc, Iso.hom_inv_id_assoc]
    have := congrArg uncurry ((sq.fac_left =≫ (cofiberSequences C).ι).trans
      (liftFunctors_ι (R := IsCofiberSequence) _ _))
    rw [uncurry_curry, Category.assoc, uncurry_natural_left] at this
    have h₁ : lift (𝟙 _) (SSet.const (nerveVertex (AsSmall.up.obj a))) =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ (Δ[1] ⊗ Δ[1]) ◁ i := rfl
    rw [h₁, Category.assoc, this, lift_fst_assoc, Category.id_comp]

/-- Two edges with the same ends and the same image under a trivial Kan fibration are homotopic. -/
private theorem homMk_eq_of_trivialKanFibrations {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : trivialKanFibrations p) {x y : X _⦋0⦌} {e e' : Edge x y} (h : e.map p = e'.map p) :
    homMk e = homMk e' := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
  have he := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences p
    (categoricalEquivalence_of_rlp_monomorphisms hp)
  obtain ⟨hf⟩ := ((SimplicialMap.isGeometricEquivalence_iff p).1 he).1.ordinary
  exact hf.map_injective (congrArg homMk h)

/-- Let `B` and `B'` be diagrams of cofiber sequences. Every transformation between the diagrams
of their top edges extends to a transformation `H` from `B` to `B'`. If `γ` is a transformation
between the squares at `a` that agrees with `H` on the top edge, then `γ` and `H` have the same
components on this square in the homotopy category. -/
theorem exists_homotopy_cofiberDiagram [C.Quasicategory] (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f)
    {B B' : smallNerve.{u} (J × (Fin 2 × Fin 2)) ⟶ C}
    (hB : ∀ b, IsCofiberSequence (squareInclusion b ≫ B))
    (hB' : ∀ b, IsCofiberSequence (squareInclusion b ≫ B'))
    (H₀ : SSet.Homotopy (smallNerveMap (topInclusion J) ≫ B)
      (smallNerveMap (topInclusion J) ≫ B')) :
    ∃ H : SSet.Homotopy B B', smallNerveMap (topInclusion J) ▷ Δ[1] ≫ H.h = H₀.h ∧
      ∀ (a : J) (γ : SSet.Homotopy (squareInclusion a ≫ B) (squareInclusion a ≫ B')),
        (ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ▷ Δ[1] ≫ γ.h = SSet.yonedaEquiv.symm
          (nerve.edgeMk (AsSmall.up.map (cylinderArrow a))).edge ▷ Δ[1] ≫ H₀.h →
        ∀ v, homMk (homEdge H ((squareInclusion a).app _ v)) = homMk (homEdge γ v) := by
  have ht₀ := trivialKanFibrations_topEdge hC h
  obtain ⟨L, hL⟩ := exists_family hB
  obtain ⟨L', hL'⟩ := exists_family hB'
  have ht' := ht₀
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht'
  have := ht' (coprod.desc (ι₀ : _ ⟶ smallNerve.{u} J ⊗ (Δ[1] : SSet.{u})) ι₁)
    (mono_coprod_desc_const_endpoints _ Δ[1] fun h ↦ by
      simpa using stdSimplex.obj₀Equiv.symm.injective h)
  let T : (Δ[1] : SSet.{u}) ⊗ (smallNerve.{u} J ⊗ Δ[1]) ⟶ C :=
    (α_ _ _ _).inv ≫ (arrowShape J).hom ▷ _ ≫ H₀.h
  have hT₀ : ι₀ ≫ curry T = L ≫ topEdge C := by
    rw [curry_topEdge hL, ← curry_natural_left]
    refine congrArg curry ?_
    change (arrowShape J).hom ≫ ι₀ ≫ H₀.h = _
    rw [H₀.h₀]
    rfl
  have hT₁ : ι₁ ≫ curry T = L' ≫ topEdge C := by
    rw [curry_topEdge hL', ← curry_natural_left]
    refine congrArg curry ?_
    change (arrowShape J).hom ≫ ι₁ ≫ H₀.h = _
    rw [H₀.h₁]
    rfl
  have sq : CommSq (coprod.desc L L') (coprod.desc ι₀ ι₁) (topEdge C) (curry T) := ⟨by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc]
      exact hT₀.symm
    · rw [coprod.inr_desc_assoc, coprod.inr_desc_assoc]
      exact hT₁.symm⟩
  have hG₀ : ι₀ ≫ sq.lift = L := by
    simpa only [coprod.inl_desc_assoc, coprod.inl_desc] using coprod.inl ≫= sq.fac_left
  have hG₁ : ι₁ ≫ sq.lift = L' := by
    simpa only [coprod.inr_desc_assoc, coprod.inr_desc] using coprod.inr ≫= sq.fac_left
  let G := sq.lift ≫ (cofiberSequences C).ι
  let H : SSet.Homotopy B B' :=
    simplicialHomotopyOfCylinder ((squareShape J).inv ▷ _ ≫ (α_ _ _ _).hom ≫ uncurry G)
      (by
        change (squareShape J).inv ≫ _ ◁ ι₀ ≫ uncurry G = B
        rw [← uncurry_natural_left, ← Category.assoc, hG₀, hL, uncurry_curry, Iso.inv_hom_id_assoc])
      (by
        change (squareShape J).inv ≫ _ ◁ ι₁ ≫ uncurry G = B'
        rw [← uncurry_natural_left, ← Category.assoc, hG₁, hL', uncurry_curry,
          Iso.inv_hom_id_assoc])
  have hH : (squareShape J).hom ▷ _ ≫ H.h = (α_ _ _ _).hom ≫ uncurry G := by
    change _ ≫ (squareShape J).inv ▷ _ ≫ _ = _
    rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  refine ⟨H, ?_, fun a γ hγ v ↦ ?_⟩
  · have : Epi ((arrowShape.{u} J).hom ▷ (Δ[1] : SSet.{u})) := inferInstance
    rw [← cancel_epi ((arrowShape.{u} J).hom ▷ (Δ[1] : SSet.{u})), ← comp_whiskerRight_assoc]
    rw [← ι₀_squareShape, comp_whiskerRight_assoc, hH]
    have h₁ : ι₀ ▷ (smallNerve.{u} J ⊗ Δ[1]) ≫ uncurry G = T := by
      rw [← uncurry_curry T, ← sq.fac_right, ← uncurry_pre_app]
      rfl
    have h₂ : ι₀ ▷ smallNerve.{u} J ▷ Δ[1] ≫ (α_ (Δ[1] ⊗ Δ[1]) _ _).hom ≫ uncurry G =
      (α_ _ _ _).hom ≫ ι₀ ▷ (smallNerve.{u} J ⊗ Δ[1]) ≫ uncurry G := rfl
    rw [h₂, h₁]
    exact Iso.hom_inv_id_assoc _ _
  · let i : (Δ[1] : SSet.{u}) ⟶ smallNerve.{u} J ⊗ Δ[1] :=
      lift (SSet.const (nerveVertex (AsSmall.up.obj a))) (𝟙 _)
    let e₁ : (Δ[1] : SSet.{u}) ⟶ (cofiberSequences C : SSet.{u}) := i ≫ sq.lift
    have h₀ : ι₀ ≫ γ.h = squareInclusion a ≫ B := γ.h₀
    have h₁ : ι₁ ≫ γ.h = squareInclusion a ≫ B' := γ.h₁
    let e₂ : (Δ[1] : SSet.{u}) ⟶ (cofiberSequences C : SSet.{u}) :=
      liftFunctors (R := IsCofiberSequence) (curry γ.h) fun b ↦ by
        rw [curry_app_vertex, Equiv.symm_apply_apply]
        obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
        fin_cases k
        · exact (congrArg IsCofiberSequence h₀).mpr (hB a)
        · exact (congrArg IsCofiberSequence h₁).mpr (hB' a)
    have he₂ : e₂ ≫ (cofiberSequences C).ι = curry γ.h :=
      liftFunctors_ι (R := IsCofiberSequence) _ _
    have hs (k : Fin 2) {L₁ B₁}
        (hL₁ : L₁ ≫ (cofiberSequences C).ι = curry ((squareShape J).hom ≫ B₁))
        (hG : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫ sq.lift = L₁)
        (hγ₁ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫ γ.h =
          squareInclusion a ≫ B₁) :
        e₁.app _ (stdSimplex.obj₀Equiv.symm k) = e₂.app _ (stdSimplex.obj₀Equiv.symm k) := by
      have hi : i.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) =
          (lift (𝟙 (smallNerve.{u} J)) (SSet.const (stdSimplex.obj₀Equiv.symm k))).app _
            (nerveVertex (AsSmall.up.obj a)) := by
        fin_cases k <;> rfl
      apply Subtype.ext
      have h₂ := congrArg (fun z ↦ z.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k)) he₂
      have h₃ := congrArg (fun z ↦ z.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj a))) hL₁
      have h₄ := congrArg (fun z ↦ z.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj a))) hG
      refine Eq.trans ?_ h₂.symm
      dsimp only at h₃ ⊢
      rw [curry_app_vertex] at h₃ ⊢
      refine Eq.trans ?_ (h₃.trans (congrArg _ hγ₁.symm))
      exact congrArg Subtype.val ((congrArg (sq.lift.app _) hi).trans h₄)
    have hs₀ := hs 0 hL hG₀ h₀
    have hs₁ := hs 1 hL' hG₁ h₁
    have ht : e₁ ≫ topEdge C = e₂ ≫ topEdge C := by
      rw [curry_topEdge he₂, hγ, Category.assoc, sq.fac_right, ← curry_natural_left]
      refine congrArg curry ?_
      rw [← lift_arrowShape]
      rfl
    have hv₁ : e₁ ≫ (cofiberSequences C).ι ≫ evalAtVertex v C =
        SSet.yonedaEquiv.symm (homEdge H ((squareInclusion a).app _ v)).edge := by
      rw [homEdge_yoneda, ← Category.assoc, comp_evalAtVertex, Category.assoc,
        uncurry_natural_left]
      have h (z) : lift (SSet.const ((squareShape.{u} J).hom.app _ z)) (𝟙 _) ≫ H.h =
          lift (SSet.const z) (𝟙 _) ≫ (squareShape.{u} J).hom ▷ _ ≫ H.h := rfl
      exact Eq.trans (by rw [hH]; rfl) (h (v, nerveVertex (AsSmall.up.obj a))).symm
    have hv₂ : e₂ ≫ (cofiberSequences C).ι ≫ evalAtVertex v C =
        SSet.yonedaEquiv.symm (homEdge γ v).edge := by
      rw [homEdge_yoneda, reassoc_of% he₂, comp_evalAtVertex, uncurry_curry]
    obtain ⟨E₁, hE₁⟩ := exists_edge_eq e₁
    obtain ⟨E₂, hE₂⟩ := exists_edge_eq e₂
    have he (k : (Δ[1] : SSet.{u}) ⟶ (cofiberSequences C : SSet.{u})) {x y} (E : Edge x y)
        (hE : SSet.yonedaEquiv.symm E.edge = k) {Y : SSet.{u}} (g : _ ⟶ Y) :
        SSet.yonedaEquiv.symm (E.map g).edge = k ≫ g := by
      rw [← hE, Edge.map_edge, yonedaEquiv_symm_comp]
    let E₂' : Edge _ _ := .mk E₂.edge (E₂.src_eq.trans hs₀.symm) (E₂.tgt_eq.trans hs₁.symm)
    have key : homMk E₁ = homMk E₂' := homMk_eq_of_trivialKanFibrations ht₀
      (Edge.ext (SSet.yonedaEquiv.symm.injective (by rw [he _ _ hE₁, he e₂ E₂' hE₂, ht])))
    let q := (cofiberSequences C).ι ≫ evalAtVertex v C
    have hE := SSet.yonedaEquiv.symm.injective ((he _ _ hE₁ q).trans hv₁)
    exact Limits.homMk_eq_of_edge_eq
      ((E₁.map q).src_eq.symm.trans ((congrArg (C.δ 1) hE).trans (Edge.src_eq _)))
      ((E₁.map q).tgt_eq.symm.trans ((congrArg (C.δ 0) hE).trans (Edge.tgt_eq _))) hE
      (SSet.yonedaEquiv.symm.injective ((he e₂ E₂' hE₂ q).trans hv₂))
      (congrArg (mapHomotopyCategory q).map key)

end HigherAlgebra.Pointed
