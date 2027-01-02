module

public import HigherAlgebra.Operad.CoproductDiagramEdges
-- We use the private lemmas `apply_last_of_mem_range` and `apply_zero_of_mem_range` about simplices
-- whose range contains the last or the first vertex.
import all HigherAlgebra.Operad.CoproductDiagramEdges
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter4.NecklaceRightMapping
import LeanFormalizations.Quasicategories.LastOuterHornFilling

/-!
# Cartesian edges of the family of coproduct diagrams

Let `C` be a quasicategory. An edge of the family of coproduct diagrams over a map `α` of finite
pointed sets is Cartesian if its components are equivalences and if the objects of its source at
the elements that `α` sends to the basepoint are final in `C` (`isCartesianEdge_of_components`).

If `C` has a final object, then the family is a Cartesian fibration over `N(Fin⁎)`
(`isCartesianFibration_family`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory (IsCartesianEdge IsCartesianFibration IsEquivalenceEdge
  exists_stdSimplex_map)
open HigherToposTheory.NerveSimplices (point edge)
open LeanFormalizations.Quasicategories (IsFinal exists_lastOuterHornExtension_of_invStruct
  lastOuterHornFinalEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CoproductDiagrams

open FinitePointed (ChosenInput IsInert ρ)
open FinitePointed.ChosenInput

variable {C : SSet.{u}}

private theorem comp_δ_last_apply {k d : ℕ} (y : (Δ[d] : SSet.{u}) ⟶ Δ[k + 1]) (i : Fin (d + 1)) :
    SSet.yonedaEquiv (y ≫ stdSimplex.δ (Fin.last (k + 2))) i = (SSet.yonedaEquiv y i).castSucc := by
  obtain ⟨φ, rfl⟩ := exists_stdSimplex_map y
  exact Fin.succAbove_last_apply _

private theorem exists_comp_δ_last {k d : ℕ} (x : (Δ[d] : SSet.{u}) ⟶ Δ[k + 2])
    (hx : Fin.last (k + 2) ∉ Set.range (SSet.yonedaEquiv x)) :
    ∃ y : (Δ[d] : SSet.{u}) ⟶ Δ[k + 1], y ≫ stdSimplex.δ (Fin.last (k + 2)) = x := by
  obtain ⟨φ, rfl⟩ := exists_stdSimplex_map x
  refine ⟨stdSimplex.map (SimplexCategory.factor_δ φ (Fin.last _)), ?_⟩
  exact (Functor.map_comp _ _ _).symm.trans (congrArg _
    (SimplexCategory.factor_δ_spec φ _ fun i hi ↦ hx ⟨i, hi⟩))

/-- A simplex that lies in a subcomplex factors through it. -/
private theorem exists_comp_ι {X : SSet.{u}} (A : X.Subcomplex) {d : ℕ} (x : Δ[d] ⟶ X)
    (hx : SSet.yonedaEquiv x ∈ A.obj _) : ∃ y : Δ[d] ⟶ (A : SSet.{u}), y ≫ A.ι = x :=
  ⟨SSet.yonedaEquiv.symm ⟨_, hx⟩, SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl)⟩

private theorem mem_horn_last_of_boundary {k d : ℕ} (x : (Δ[d] : SSet.{u}) ⟶ Δ[k + 1])
    (hx : SSet.yonedaEquiv x ∈ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj _) :
    SSet.yonedaEquiv (x ≫ stdSimplex.δ (Fin.last (k + 2))) ∈
      (Λ[k + 2, Fin.last (k + 2)] : (Δ[k + 2] : SSet.{u}).Subcomplex).obj _ := by
  obtain ⟨i, hi⟩ := (mem_boundary_iff_notMem_range _).1 hx
  refine (mem_horn_iff_notMem_range _ _).2 ⟨i.castSucc, (Fin.castSucc_lt_last i).ne, ?_⟩
  rintro ⟨l, hl⟩
  rw [comp_δ_last_apply] at hl
  exact hi ⟨l, Fin.castSucc_injective _ hl⟩

private theorem mem_boundary_of_mem_horn_last {k d : ℕ} (x : (Δ[d] : SSet.{u}) ⟶ Δ[k + 1])
    (hx : SSet.yonedaEquiv (x ≫ stdSimplex.δ (Fin.last (k + 2))) ∈
      (Λ[k + 2, Fin.last (k + 2)] : (Δ[k + 2] : SSet.{u}).Subcomplex).obj _) :
    SSet.yonedaEquiv x ∈ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj _ := by
  obtain ⟨i, hi, hi'⟩ := (mem_horn_iff_notMem_range _ _).1 hx
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
  refine (mem_boundary_iff_notMem_range _).2 ⟨i, ?_⟩
  rintro ⟨l, hl⟩
  exact hi' ⟨l, (comp_δ_last_apply x l).trans (congrArg _ hl)⟩

private theorem apply_zero_of_notMem_horn_last {k d : ℕ} (x : (Δ[d] : SSet.{u}) ⟶ Δ[k + 2])
    (hx : SSet.yonedaEquiv x ∉
      (Λ[k + 2, Fin.last (k + 2)] : (Δ[k + 2] : SSet.{u}).Subcomplex).obj _) :
    SSet.yonedaEquiv x 0 = 0 := by
  refine apply_zero_of_mem_range _ (by_contra fun h ↦ hx ?_)
  exact (mem_horn_iff_notMem_range _ _).2 ⟨0, (Fin.last_pos).ne, h⟩

/-- A choice of ordinary elements over a simplex is determined by its restriction to a simplex
that contains the first vertex. -/
private theorem section_ext {n d : ℕ} {b : Δ[n] ⟶ FinitePointed.nerve.{u}}
    {g g' : Δ[n] ⟶ nerve ChosenInput.{u}} (hg : b = g ≫ nerveMap projection)
    (hg' : b = g' ≫ nerveMap projection) (x : Δ[d] ⟶ Δ[n]) (hx : SSet.yonedaEquiv x 0 = 0)
    (h : x ≫ g = x ≫ g') : g = g' := by
  obtain ⟨φ, rfl⟩ := exists_stdSimplex_map x
  let κ : (Δ[1] : SSet.{u}) ⟶ Δ[n] :=
    stdSimplex.map (SimplexCategory.mkOfLe (φ.toOrderHom (Fin.last d)) (Fin.last n) (Fin.le_last _))
  have hκ : stdSimplex.δ 1 ≫ κ =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ (Fin.last d)) ≫ stdSimplex.map φ := by
    refine (Functor.map_comp _ _ _).symm.trans
      (Eq.trans (congrArg _ ?_) (Functor.map_comp _ _ _))
    ext i : 3
    fin_cases i
    rfl
  exact (existsUnique_section_of_edge b (stdSimplex.map φ)
    (by rw [hx]; exact isInert_initialArrow_zero b) (stdSimplex.map φ ≫ g)
    (by rw [Category.assoc, ← hg]) κ (κ ≫ g) (by rw [Category.assoc, ← hg]) rfl hκ
    (by rw [reassoc_of% hκ])).unique ⟨hg, rfl⟩ ⟨hg', h.symm⟩

/-- The boundary of the face opposite to the last vertex lies in the last outer horn. -/
private theorem exists_boundaryFace (k : ℕ) :
    ∃ β : (∂Δ[k + 1] : SSet.{u}) ⟶ (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}),
      β ≫ (Λ[k + 2, Fin.last (k + 2)]).ι =
        (∂Δ[k + 1]).ι ≫ stdSimplex.δ (Fin.last (k + 2)) := by
  refine ⟨Subcomplex.lift ((∂Δ[k + 1]).ι ≫ stdSimplex.δ (Fin.last (k + 2))) ?_,
    Subcomplex.lift_ι _ _⟩
  rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
  have := mem_horn_last_of_boundary (SSet.yonedaEquiv.symm x.1)
    (by rw [Equiv.apply_symm_apply]; exact x.2)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
  exact this

/-- An edge over `α` is Cartesian if its components are equivalences and if the objects of its
source at the elements that `α` sends to the basepoint are final. -/
theorem isCartesianEdge_of_components [C.Quasicategory] {M N : FinitePointed.{u}} {α : M ⟶ N}
    (e : Δ[1] ⟶ (family C).left) (he : e ≫ (family C).hom = edge.{u, u} α)
    (H : ∀ (g : Δ[1] ⟶ nerve ChosenInput.{u})
      (hg : e ≫ (family C).hom = g ≫ nerveMap projection), IsEquivalenceEdge (component e g hg))
    (H₀ : ∀ (i : ULift.{u} (Fin M.arity)), α.toFun (some i) = none →
      ∀ h, IsFinal C (SSet.yonedaEquiv (component (stdSimplex.δ 1 ≫ e) (vertex M i) h))) :
    IsCartesianEdge (family C).hom e := by
  rw [HigherToposTheory.isCartesianEdge_iff_hasLift_lastOuterHorn]
  intro n f b sq hf
  let k := 0 + n
  let j := (horn.{u} (k + 2) (Fin.last (k + 2))).ι
  let δ : (Δ[k + 1] : SSet.{u}) ⟶ Δ[k + 2] := stdSimplex.δ (Fin.last (k + 2))
  obtain ⟨β, hβ⟩ := exists_boundaryFace.{u} k
  have hjb : f ≫ (family C).hom = j ≫ b := sq.w
  let ε := lastOuterHornFinalEdge.{u} n
  let κ : (Δ[1] : SSet.{u}) ⟶ Δ[k + 2] := stdSimplex.map (SimplexCategory.mkOfLe
    (Fin.last (k + 1)).castSucc (Fin.last (k + 2)) (Fin.le_last _))
  have hε : ε ≫ j = κ :=
    LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion n
  have hκb : κ ≫ b = edge.{u, u} α := by
    rw [← hε, Category.assoc, ← hjb, ← he, ← hf, Category.assoc]
  -- Components on the whole simplex: the final edge of the horn is an equivalence.
  have key (g : Δ[k + 2] ⟶ nerve ChosenInput.{u}) (hg : b = g ≫ nerveMap projection) :
      ∃ G : Δ[k + 2] ⟶ C, component f (j ≫ g) (by rw [hjb, hg, Category.assoc]) = j ≫ G := by
    have h := H (ε ≫ j ≫ g) (by rw [← hf, Category.assoc, hjb, hg]; simp only [Category.assoc]; rfl)
    obtain ⟨l, hl⟩ := exists_lastOuterHornExtension_of_invStruct n
      (component f (j ≫ g) (by rw [hjb, hg, Category.assoc])) (by
        rw [comp_component, component_congr hf rfl]
        exact (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1 h)
    exact ⟨l, hl.symm⟩
  choose G hG using key
  -- The remaining choices live on the last face and end in an element that goes to the basepoint.
  have hβb : (β ≫ f) ≫ (family C).hom = (∂Δ[k + 1]).ι ≫ δ ≫ b := by
    rw [Category.assoc, hjb, ← Category.assoc, hβ, Category.assoc]
  have hκδ : stdSimplex.δ 1 ≫ κ =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1))) ≫ δ := by
    refine (Functor.map_comp _ _ _).symm.trans
      (Eq.trans (congrArg _ ?_) (Functor.map_comp _ _ _))
    ext i : 3
    fin_cases i
    exact (Fin.succAbove_last_apply _).symm
  have hδ₀ : SSet.yonedaEquiv δ 0 = 0 := Fin.succAbove_last_apply 0
  obtain ⟨v, hv⟩ : ∃ v : (Δ[0] : SSet.{u}) ⟶ (∂Δ[k + 1] : SSet.{u}), v = SSet.yonedaEquiv.symm
      (LeanFormalizations.Quasicategories.boundaryLastVertex k) := ⟨_, rfl⟩
  have hv' : v ≫ (∂Δ[k + 1]).ι =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1))) := by
    apply SSet.yonedaEquiv.injective
    rw [hv, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_map]
    apply stdSimplex.ext
    intro i
    fin_cases i
    rfl
  have hvβ : v ≫ β = stdSimplex.δ 1 ≫ ε := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, hε, hκδ, ← hv', Category.assoc, ← hβ]
  have key' (g : {g : Δ[k + 1] ⟶ nerve ChosenInput.{u} // δ ≫ b = g ≫ nerveMap projection ∧
      ¬∃ g', b = g' ≫ nerveMap projection ∧ δ ≫ g' = g}) :
      ∃ G : Δ[k + 1] ⟶ C, component (β ≫ f) ((∂Δ[k + 1]).ι ≫ g.1)
        (hβb.trans ((congrArg (_ ≫ ·) g.2.1).trans (Category.assoc _ _ _).symm)) =
          (∂Δ[k + 1]).ι ≫ G := by
    obtain ⟨g, hg, hg'⟩ := g
    obtain ⟨i, hi⟩ := exists_eq_vertex (M := M)
      (g := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1))) ≫ g) (by
        rw [Category.assoc, ← hg, ← Category.assoc, ← hκδ, Category.assoc, hκb]
        exact (HigherToposTheory.NerveSimplices.edge_source α).symm)
    have hα : α.toFun (some i) = none := by
      by_contra hne
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hne
      obtain ⟨g', hg₁, -⟩ := existsUnique_section_of_edge b δ
        (by rw [hδ₀]; exact isInert_initialArrow_zero b) g hg κ (inputEdge α hl)
        (hκb.trans (inputEdge_projection α hl).symm) rfl hκδ
        ((δ_one_inputEdge α hl).trans hi.symm)
      exact hg' ⟨g', hg₁⟩
    have h₀ : (stdSimplex.δ 1 ≫ e) ≫ (family C).hom = vertex M i ≫ nerveMap projection :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he).trans
        ((HigherToposTheory.NerveSimplices.edge_source α).trans (vertex_projection M i).symm))
    obtain ⟨l, hl⟩ := H₀ i hα h₀ k
      (component (β ≫ f) ((∂Δ[k + 1]).ι ≫ g) (by rw [hβb, hg, Category.assoc])) (by
        have h₁ : v ≫ component (β ≫ f) ((∂Δ[k + 1]).ι ≫ g) (by rw [hβb, hg, Category.assoc]) =
            component (stdSimplex.δ 1 ≫ e) (vertex M i) h₀ :=
          (comp_component _ _ _ _).trans (component_congr (by rw [reassoc_of% hvβ, hf])
            (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) hv')).trans hi) _)
        rw [← h₁, SSet.yonedaEquiv_comp, hv, Equiv.apply_symm_apply])
    exact ⟨l, hl.symm⟩
  choose G' hG' using key'
  have hδ : Mono δ := inferInstanceAs (Mono (stdSimplex.δ _))
  refine Exists.elim (exists_lift b (κ := Unit) (fun _ ↦ j) (fun _ ↦ f) (fun _ ↦ hjb)
    (ι := {g : Δ[k + 2] ⟶ nerve ChosenInput.{u} // b = g ≫ nerveMap projection} ⊕
      {g : Δ[k + 1] ⟶ nerve ChosenInput.{u} // δ ≫ b = g ≫ nerveMap projection ∧
        ¬∃ g', b = g' ≫ nerveMap projection ∧ δ ≫ g' = g})
    (T := Sum.elim (fun _ ↦ Δ[k + 2]) fun _ ↦ Δ[k + 1])
    (Sum.rec (fun _ ↦ 𝟙 _) fun _ ↦ δ) (Sum.rec (fun g ↦ g.1) fun g ↦ g.1)
    (Sum.rec (fun g ↦ (Category.id_comp b).trans g.2) fun g ↦ g.2.1)
    (Sum.rec (fun g ↦ G g.1 g.2) G') ?_ ?_ ?_ ?_) fun l ⟨hl, hl', _⟩ ↦ ?_
  · intro d x γ h
    by_cases hx : SSet.yonedaEquiv x ∈ (Λ[k + 2, Fin.last (k + 2)]).obj _
    · exact .inl ⟨(), exists_comp_ι _ x hx⟩
    · refine .inr ?_
      have hr (i) (hi : i ≠ Fin.last (k + 2)) : i ∈ Set.range (SSet.yonedaEquiv x) := by
        by_contra h'
        exact hx ((mem_horn_iff_notMem_range _ _).2 ⟨i, hi, h'⟩)
      have hx₀ := apply_zero_of_notMem_horn_last x hx
      by_cases hl : Fin.last (k + 2) ∈ Set.range (SSet.yonedaEquiv x)
      · obtain ⟨g, ⟨hg, hg'⟩, -⟩ := existsUnique_section b x
          (apply_last_of_mem_range _ hl) (by rw [hx₀]; exact isInert_initialArrow_zero b) γ h
        exact ⟨.inl ⟨g, hg⟩, x, Category.comp_id x, hg'⟩
      · obtain ⟨y, rfl⟩ := exists_comp_δ_last x hl
        have hy (i) : i ∈ Set.range (SSet.yonedaEquiv y) := by
          obtain ⟨t, ht⟩ := hr i.castSucc (Fin.castSucc_lt_last i).ne
          exact ⟨t, Fin.castSucc_injective _ ((comp_δ_last_apply y t).symm.trans ht)⟩
        obtain ⟨g, ⟨hg, hg'⟩, -⟩ := existsUnique_section (δ ≫ b) y
          (apply_last_of_mem_range _ (hy _))
          (by rw [apply_zero_of_mem_range _ (hy 0)]; exact isInert_initialArrow_zero (δ ≫ b)) γ
            ((Category.assoc _ _ _).symm.trans h)
        by_cases hg₁ : ∃ g', b = g' ≫ nerveMap projection ∧ δ ≫ g' = g
        · obtain ⟨g', hg₁, rfl⟩ := hg₁
          exact ⟨.inl ⟨g', hg₁⟩, y ≫ δ, Category.comp_id _, (Category.assoc _ _ _).trans hg'⟩
        · exact ⟨.inr ⟨g, hg, hg₁⟩, y, rfl, hg'⟩
  · intro d _ _ x y h
    rw [(cancel_mono j).1 h]
  · rintro d _ (g | g) x y h
    · have h' : x ≫ j = y := h.trans (Category.comp_id y)
      subst h'
      refine (component_congr rfl (Category.assoc _ _ _) _).trans
        ((comp_component x f (j ≫ g.1) (by rw [hjb, Category.assoc, ← g.2])).symm.trans ?_)
      exact (congrArg (x ≫ ·) (hG g.1 g.2)).trans (Category.assoc _ _ _).symm
    · obtain ⟨y, rfl⟩ : ∃ y' : Δ[d] ⟶ Δ[k + 1], y' = y := ⟨y, rfl⟩
      have h : x ≫ j = y ≫ δ := h
      have hm : SSet.yonedaEquiv (x ≫ j) ∈ (Λ[k + 2, Fin.last (k + 2)]).obj _ := by
        rw [SSet.yonedaEquiv_comp]
        exact (SSet.yonedaEquiv x).2
      obtain ⟨y, rfl⟩ := exists_comp_ι (∂Δ[k + 1]) y
        (mem_boundary_of_mem_horn_last y (by rwa [h] at hm))
      have h' : x = y ≫ β := (cancel_mono j).1 (h.trans ((Category.assoc _ _ _).trans
        ((congrArg (y ≫ ·) hβ.symm).trans (Category.assoc _ _ _).symm)))
      subst h'
      refine (component_congr (Category.assoc _ _ _) (Category.assoc _ _ _) _).trans
        ((comp_component y (β ≫ f) ((∂Δ[k + 1]).ι ≫ g.1)
          (hβb.trans ((congrArg (_ ≫ ·) g.2.1).trans (Category.assoc _ _ _).symm))).symm.trans ?_)
      exact (congrArg (y ≫ ·) (hG' g)).trans (Category.assoc _ _ _).symm
  · have hx' {d : ℕ} (x : Δ[d] ⟶ Δ[k + 2]) (hx : ∀ (_ : Unit) y, y ≫ j ≠ x) :
        SSet.yonedaEquiv x 0 = 0 :=
      apply_zero_of_notMem_horn_last x fun h ↦
        let ⟨y, hy⟩ := exists_comp_ι _ x h
        hx () y hy
    have hy {d : ℕ} (y : Δ[d] ⟶ Δ[k + 1]) (h : SSet.yonedaEquiv (y ≫ δ) 0 = 0) :
        SSet.yonedaEquiv y 0 = 0 :=
      Fin.castSucc_injective _ ((comp_δ_last_apply y 0).symm.trans h)
    rintro d (g | g) (g' | g') y y' h h' hx
    · obtain rfl : y = y' := (Category.comp_id y).symm.trans (h.trans (Category.comp_id y'))
      obtain rfl : g = g' := Subtype.ext
        (section_ext g.2 g'.2 y (hx' y ((Category.comp_id y).symm ▸ hx)) h')
      rfl
    · have h : y = y' ≫ δ := (Category.comp_id y).symm.trans h
      subst h
      refine (g'.2.2 ⟨g, g.2, section_ext (g := δ ≫ g.1) ?_ g'.2.1 y' (hy _ (hx' _ ?_)) ?_⟩).elim
      · rw [Category.assoc, ← g.2]
      · exact (Category.comp_id (y' ≫ δ)).symm ▸ hx
      · exact (Category.assoc _ _ _).symm.trans h'
    · have h : y' = y ≫ δ := (Category.comp_id y').symm.trans h.symm
      subst h
      refine (g.2.2 ⟨g', g'.2, section_ext (g := δ ≫ g'.1) ?_ g.2.1 y (hy _ (hx' _ hx)) ?_⟩).elim
      · rw [Category.assoc, ← g'.2]
      · exact (Category.assoc _ _ _).symm.trans h'.symm
    · obtain rfl : y = y' := (cancel_mono δ).1 h
      obtain rfl : g = g' := Subtype.ext (section_ext g.2.1 g'.2.1 y (hy _ (hx' _ hx)) h')
      rfl
  · exact ⟨⟨⟨l, hl (), hl'⟩⟩⟩

private theorem comp_δ_zero_apply {d : ℕ} (z : (Δ[d] : SSet.{u}) ⟶ Δ[0]) (i : Fin (d + 1)) :
    SSet.yonedaEquiv (z ≫ stdSimplex.δ (0 : Fin 2)) i = 1 := by
  rw [SSet.yonedaEquiv_comp]
  exact congrArg (Fin.succAbove 0) (Subsingleton.elim (α := Fin 1) (SSet.yonedaEquiv z i) 0)

private theorem comp_δ_one_apply {d : ℕ} (z : (Δ[d] : SSet.{u}) ⟶ Δ[0]) (i : Fin (d + 1)) :
    SSet.yonedaEquiv (z ≫ stdSimplex.δ (1 : Fin 2)) i = 0 := by
  rw [SSet.yonedaEquiv_comp]
  exact congrArg (Fin.succAbove 1) (Subsingleton.elim (α := Fin 1) (SSet.yonedaEquiv z i) 0)

private theorem eq_of_comp_vertex_eq {M : FinitePointed.{u}} {d : ℕ}
    {z : (Δ[d] : SSet.{u}) ⟶ Δ[0]} {i i' : ULift.{u} (Fin M.arity)}
    (h : z ≫ vertex M i = z ≫ vertex M i') : i = i' := by
  refine vertex_injective M ?_
  have hz : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0) ≫ z = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← Category.id_comp (vertex M i), ← hz, Category.assoc, h, reassoc_of% hz]

/-- Let `c` be a final object of `C`. Each morphism `α` of pointed sets has a Cartesian lift with
given target. Its components are constant, and its source is `c` at the elements that `α` sends to
the basepoint. -/
theorem exists_cartesian_lift [C.Quasicategory] {c : C _⦋0⦌} (hc : IsFinal C c)
    {M N : FinitePointed.{u}} (α : M ⟶ N) (y : (Δ[0] : SSet.{u}) ⟶ (family C).left)
    (hy : y ≫ (family C).hom = point.{u, u} N) :
    ∃ (e : (Δ[1] : SSet.{u}) ⟶ (family C).left) (he : e ≫ (family C).hom = edge.{u, u} α),
      stdSimplex.δ 0 ≫ e = y ∧ IsCartesianEdge (family C).hom e ∧
      (∀ (g : Δ[1] ⟶ nerve ChosenInput.{u}) (hg : edge.{u, u} α = g ≫ nerveMap projection),
        component e g (he.trans hg) = stdSimplex.σ 0 ≫ component y (stdSimplex.δ 0 ≫ g) (by
          rw [hy, Category.assoc, ← hg, HigherToposTheory.NerveSimplices.edge_target])) ∧
      ∀ (i : ULift.{u} (Fin M.arity)), α.toFun (some i) = none →
        ∀ h, component (stdSimplex.δ 1 ≫ e) (vertex M i) h = SSet.yonedaEquiv.symm c := by
  have hy' (g : Δ[1] ⟶ nerve ChosenInput.{u}) (hg : edge.{u, u} α = g ≫ nerveMap projection) :
      y ≫ (family C).hom = (stdSimplex.δ 0 ≫ g) ≫ nerveMap projection := by
    rw [hy, Category.assoc, ← hg, HigherToposTheory.NerveSimplices.edge_target]
  have hσ (k : Fin 2) : stdSimplex.δ k ≫ stdSimplex.σ 0 = 𝟙 (Δ[0] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  -- A simplex of `Δ[1]` is the constant simplex at `1`, or it starts at the vertex `0`.
  have h₁ {d : ℕ} (x : (Δ[d] : SSet.{u}) ⟶ Δ[1]) (hx : SSet.yonedaEquiv x 0 ≠ 0) :
      ∃ z : Δ[d] ⟶ Δ[0], z ≫ stdSimplex.δ 0 = x := by
    refine ⟨stdSimplex.isTerminalObj₀.from _, SSet.yonedaEquiv.injective
      (stdSimplex.ext _ _ fun i ↦ (comp_δ_zero_apply _ i).trans (le_antisymm ?_ (Fin.le_last _)))⟩
    have h : SSet.yonedaEquiv x 0 = 1 := Fin.eq_one_of_ne_zero _ hx
    exact h.symm.le.trans (stdSimplex.monotone_apply _ (Fin.zero_le i))
  have h₀ {d : ℕ} (x : (Δ[d] : SSet.{u}) ⟶ Δ[1]) (hx : SSet.yonedaEquiv x (Fin.last d) ≠ 1) :
      ∃ z : Δ[d] ⟶ Δ[0], z ≫ stdSimplex.δ 1 = x := by
    refine ⟨stdSimplex.isTerminalObj₀.from _, SSet.yonedaEquiv.injective
      (stdSimplex.ext _ _ fun i ↦ (comp_δ_one_apply _ i).trans (le_antisymm (Fin.zero_le _) ?_))⟩
    have h : SSet.yonedaEquiv x (Fin.last d) = 0 :=
      by_contra fun h ↦ hx (Fin.eq_one_of_ne_zero _ h)
    exact (stdSimplex.monotone_apply _ (Fin.le_last i)).trans h.le
  have hsec {d : ℕ} (x : (Δ[d] : SSet.{u}) ⟶ Δ[1])
      (hx : ∀ (_ : Unit) z, z ≫ stdSimplex.δ 0 ≠ x) : SSet.yonedaEquiv x 0 = 0 :=
    by_contra fun h ↦ let ⟨z, hz⟩ := h₁ x h; hx () z hz
  have hne {d : ℕ} (x z : (Δ[d] : SSet.{u}) ⟶ Δ[0]) (h : x ≫ stdSimplex.δ 0 =
      z ≫ stdSimplex.δ (1 : Fin 2)) : False := by
    have h' := comp_δ_zero_apply x 0
    rw [h, comp_δ_one_apply] at h'
    exact zero_ne_one h'
  have hlost {d : ℕ} (z : (Δ[d] : SSet.{u}) ⟶ Δ[0]) {g : Δ[1] ⟶ nerve ChosenInput.{u}}
      (hg : edge.{u, u} α = g ≫ nerveMap projection)
      (i : {i : ULift.{u} (Fin M.arity) // α.toFun (some i) = none})
      (h : (z ≫ stdSimplex.δ 1) ≫ g = z ≫ vertex M i.1) : False := by
    obtain ⟨i', j, hj, rfl⟩ := exists_eq_inputEdge hg
    rw [Category.assoc, δ_one_inputEdge] at h
    obtain rfl := eq_of_comp_vertex_eq h
    exact Option.some_ne_none j (hj.symm.trans i.2)
  obtain ⟨e, he₀, he, H⟩ : ∃ e : Δ[1] ⟶ (family C).left, stdSimplex.δ 0 ≫ e = y ∧
      ∃ he : e ≫ (family C).hom = edge.{u, u} α,
        (∀ (g : Δ[1] ⟶ nerve ChosenInput.{u}) (hg : edge.{u, u} α = g ≫ nerveMap projection),
          component e g (he.trans hg) = stdSimplex.σ 0 ≫ component y (stdSimplex.δ 0 ≫ g)
            (hy' g hg)) ∧
        ∀ (i : ULift.{u} (Fin M.arity)), α.toFun (some i) = none →
          ∀ h, component (stdSimplex.δ 1 ≫ e) (vertex M i) h = SSet.yonedaEquiv.symm c := by
    refine Exists.elim (exists_lift (edge.{u, u} α) (κ := Unit)
      (fun _ ↦ stdSimplex.δ 0) (fun _ ↦ y)
      (fun _ ↦ hy.trans (HigherToposTheory.NerveSimplices.edge_target α).symm)
      (ι := {g : Δ[1] ⟶ nerve ChosenInput.{u} // edge.{u, u} α = g ≫ nerveMap projection} ⊕
        {i : ULift.{u} (Fin M.arity) // α.toFun (some i) = none})
      (T := Sum.elim (fun _ ↦ Δ[1]) fun _ ↦ Δ[0])
      (Sum.rec (fun _ ↦ 𝟙 _) fun _ ↦ stdSimplex.δ 1)
      (Sum.rec (fun g ↦ g.1) fun i ↦ vertex M i.1)
      (Sum.rec (fun g ↦ (Category.id_comp _).trans g.2) fun i ↦
        (HigherToposTheory.NerveSimplices.edge_source α).trans (vertex_projection M i.1).symm)
      (Sum.rec (fun g ↦ stdSimplex.σ 0 ≫ component y (stdSimplex.δ 0 ≫ g.1) (hy' g.1 g.2))
        fun _ ↦ SSet.yonedaEquiv.symm c) ?_ ?_ ?_ ?_) fun e ⟨he₀, he, H⟩ ↦
        ⟨e, he₀ (), he, fun g hg ↦ ?_, fun i hi h ↦ H (.inr ⟨i, hi⟩)⟩
    · intro d x γ h
      by_cases hx : SSet.yonedaEquiv x 0 = 0
      · refine .inr ?_
        by_cases hx' : SSet.yonedaEquiv x (Fin.last d) = 1
        · obtain ⟨g, ⟨hg, hg'⟩, -⟩ := existsUnique_section _ x hx'
            (by rw [hx]; exact isInert_initialArrow_zero _) γ h
          exact ⟨.inl ⟨g, hg⟩, x, Category.comp_id x, hg'⟩
        · obtain ⟨z, rfl⟩ := h₀ x hx'
          obtain ⟨g, ⟨hg, hg'⟩, -⟩ := existsUnique_section (point.{u, u} M) z
            (Subsingleton.elim (α := Fin 1) _ _) (by
              rw [Subsingleton.elim (α := Fin 1) (SSet.yonedaEquiv z 0) 0]
              exact isInert_initialArrow_zero _) γ (by
              rw [← h, Category.assoc, HigherToposTheory.NerveSimplices.edge_source])
          obtain ⟨i, rfl⟩ := exists_eq_vertex hg
          cases hi : α.toFun (some i) with
          | none => exact ⟨.inr ⟨i, hi⟩, z, rfl, hg'⟩
          | some j =>
            refine ⟨.inl ⟨inputEdge α hi, (inputEdge_projection α hi).symm⟩, z ≫ stdSimplex.δ 1,
              Category.comp_id _, ?_⟩
            exact (Category.assoc _ _ _).trans ((congrArg _ (δ_one_inputEdge α hi)).trans hg')
      · exact .inl ⟨(), h₁ x hx⟩
    · intro d _ _ x x' _
      rw [stdSimplex.isTerminalObj₀.hom_ext x x']
    · rintro d _ (g | i) x z h
      · obtain rfl : x ≫ stdSimplex.δ 0 = z := h.trans (Category.comp_id z)
        refine (component_congr rfl (Category.assoc _ _ _) _).trans
          ((comp_component x y (stdSimplex.δ 0 ≫ g.1) (hy' g.1 g.2)).symm.trans ?_)
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine congrArg (x ≫ ·) ?_
        exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) (hσ 0).symm).trans
          (Category.assoc _ _ _))
      · exact (hne x z h).elim
    · rintro d (g | i) (g' | i') z z' h h' hx
      · obtain rfl : z = z' := (Category.comp_id z).symm.trans (h.trans (Category.comp_id z'))
        obtain rfl : g = g' := Subtype.ext
          (section_ext g.2 g'.2 z (hsec z ((Category.comp_id z).symm ▸ hx)) h')
        rfl
      · exact (hlost z' g.2 i' (((Category.comp_id z).symm.trans h) ▸ h')).elim
      · exact (hlost z g'.2 i (((Category.comp_id z').symm.trans h.symm) ▸ h'.symm)).elim
      · obtain rfl : z = z' := stdSimplex.isTerminalObj₀.hom_ext _ _
        obtain rfl : i = i' := Subtype.ext (eq_of_comp_vertex_eq h')
        rfl
    · refine (component_congr (Category.id_comp e).symm rfl _).trans (H (.inl ⟨g, hg⟩))
  refine ⟨e, he, he₀, isCartesianEdge_of_components e he (fun g hg ↦ ?_) fun i hi h ↦ ?_, H⟩
  · rw [H.1 g (he.symm.trans hg)]
    exact isEquivalenceEdge_σ_comp _
  · rw [H.2 i hi, Equiv.apply_symm_apply]
    exact hc

/-- If `C` has a final object, then the family of coproduct diagrams is a Cartesian fibration. -/
theorem isCartesianFibration_family [C.Quasicategory] {c : C _⦋0⦌} (hc : IsFinal C c) :
    IsCartesianFibration (family C).hom := by
  refine ⟨(HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance,
    fun f y hy ↦ ?_⟩
  obtain ⟨M, N, α, rfl⟩ := HigherToposTheory.NerveSimplices.edge_exists f
  rw [HigherToposTheory.NerveSimplices.edge_target] at hy
  obtain ⟨e, he, hy, h, -⟩ := exists_cartesian_lift hc α y hy
  exact ⟨e, hy, he, h⟩

end HigherAlgebra.Operad.CoproductDiagrams
