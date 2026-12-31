module

public import HigherAlgebra.Quasicategories.MappingSpaceFamilies
public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.NormalizedUnitCylinder

/-!
# Composites of pointed simplices of mapping spaces with an edge

Let `β` be a simplex of the mapping space from `x` to `y` which is constant on its boundary, and let
`g` be an edge from `y` to `z`. A composite of `β` and `g` is given by a family of triangles which
is constant on the boundary of the simplex. The faces of the triangles are the family of arrows `β`,
the edge `g` and a family of arrows from `x` to `z`, which is the composite.

Such a family of triangles is the same as a family of squares whose left side is the identity of `x`
and whose right side is `g`. So it gives a pointed simplex of a mapping space in the quasicategory
of arrows, and `β` and the composite are its images under evaluation at the ends. In degree zero the
composite of pointed simplices is the composition of the homotopy category.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
  (uncurry_const_functionSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (arrowEndpoint arrowVertexOfEdge
  arrowVertexOfEdge_endpoint_one arrowVertexOfEdge_endpoint_zero arrowVertexOfEdge_eq
  boundaryLastVertex cylinderMappingFiber cylinderMappingFiberHomEquiv
  cylinderMappingFiberHomEquiv_naturality cylinderMappingFiberVertexEquiv curry_arrowEndpoint
  leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {C : SSet.{u}} {x y z : C _⦋0⦌} {n : ℕ}

/-- The pointed simplex `γ` of the mapping space from `x` to `z` is a composite of the pointed
simplex `β` of the mapping space from `x` to `y` with the edge `g`. This is witnessed by a family of
triangles which is constant on the boundary of the simplex. -/
@[expose] def IsPointedComposite {o : (cylinderMappingFiber x y) _⦋0⦌}
    {o' : (cylinderMappingFiber x z) _⦋0⦌} (β : (cylinderMappingFiber x y).PtSimplex n o)
    (g : SSet.Edge y z) (γ : (cylinderMappingFiber x z).PtSimplex n o') : Prop :=
  ∃ H : (Δ[2] : SSet.{u}) ⊗ Δ[n] ⟶ C,
    SSet.stdSimplex.δ 2 ▷ (Δ[n] : SSet.{u}) ≫ H = (cylinderMappingFiberHomEquiv x y β.map).val ∧
    SSet.stdSimplex.δ 0 ▷ (Δ[n] : SSet.{u}) ≫ H = fst _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
    SSet.stdSimplex.δ 1 ▷ (Δ[n] : SSet.{u}) ≫ H = (cylinderMappingFiberHomEquiv x z γ.map).val ∧
    ∃ T : (Δ[2] : SSet.{u}) ⟶ C,
      (Δ[2] : SSet.{u}) ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ H = fst _ _ ≫ T

/-! ### From triangles to squares -/

/-- The map from the square to the triangle which collapses the side over the first vertex of the
second factor. -/
private def collapse : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app _ := ↾fun v => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => if SSet.stdSimplex.asOrderHom v.2 i = 0 then 0
        else (SSet.stdSimplex.asOrderHom v.1 i).succ, by
      intro i j hij
      have h₁ := (SSet.stdSimplex.asOrderHom v.1).monotone hij
      have h₂ := (SSet.stdSimplex.asOrderHom v.2).monotone hij
      by_cases hi : SSet.stdSimplex.asOrderHom v.2 i = 0
      · simp [hi]
      · have hj : SSet.stdSimplex.asOrderHom v.2 j ≠ 0 := fun h => hi (Fin.le_zero_iff.1 (h ▸ h₂))
        simpa only [hi, hj, ite_false, Fin.succ_le_succ_iff] using h₁⟩)
  naturality _ _ _ := rfl

/-- The family of squares given by a family of triangles. -/
private def prism (K : SSet.{u}) : (Δ[1] : SSet.{u}) ⊗ (Δ[1] ⊗ K) ⟶ Δ[2] ⊗ K :=
  (α_ _ _ _).inv ≫ collapse ▷ K

private theorem prism_naturality {K L : SSet.{u}} (k : L ⟶ K) :
    (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ k) ≫ prism K = prism L ≫ (Δ[2] : SSet.{u}) ◁ k := by
  rw [prism, prism, Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc]

/-- Two maps to `Δ[2] ⊗ K` are equal if they have the same values. -/
private theorem hom_ext_triangle {A K : SSet.{u}} {f g : A ⟶ Δ[2] ⊗ K}
    (h : f ≫ snd _ _ = g ≫ snd _ _) (h' : ∀ (m : SimplexCategoryᵒᵖ) (a : A.obj m) i,
      SSet.stdSimplex.asOrderHom (f.app m a).1 i = SSet.stdSimplex.asOrderHom (g.app m a).1 i) :
    f = g := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ h
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  exact fun a => SSet.stdSimplex.ext _ _ (h' m a)

private theorem endpoint_zero_comp_prism (K : SSet.{u}) :
    leftCylinderEndpoint 0 (Δ[1] ⊗ K) ≫ prism K = SSet.stdSimplex.δ 2 ▷ K := by
  refine hom_ext_triangle (by simp [prism, leftCylinderEndpoint]) fun m a i => ?_
  change (if SSet.stdSimplex.asOrderHom a.1 i = 0 then 0 else Fin.succ 0) =
    Fin.succAbove 2 (SSet.stdSimplex.asOrderHom a.1 i)
  generalize SSet.stdSimplex.asOrderHom a.1 i = j
  fin_cases j <;> rfl

private theorem endpoint_one_comp_prism (K : SSet.{u}) :
    leftCylinderEndpoint 1 (Δ[1] ⊗ K) ≫ prism K = SSet.stdSimplex.δ 1 ▷ K := by
  refine hom_ext_triangle (by simp [prism, leftCylinderEndpoint]) fun m a i => ?_
  change (if SSet.stdSimplex.asOrderHom a.1 i = 0 then 0 else Fin.succ 1) =
    Fin.succAbove 1 (SSet.stdSimplex.asOrderHom a.1 i)
  generalize SSet.stdSimplex.asOrderHom a.1 i = j
  fin_cases j <;> rfl

private theorem whiskerLeft_endpoint_zero_comp_prism (K : SSet.{u}) :
    (Δ[1] : SSet.{u}) ◁ leftCylinderEndpoint 0 K ≫ prism K =
      snd _ _ ≫ leftCylinderEndpoint 0 K ≫ SSet.stdSimplex.δ 2 ▷ K :=
  hom_ext_triangle (by simp [prism, leftCylinderEndpoint]) fun _ _ _ => rfl

private theorem whiskerLeft_endpoint_one_comp_prism (K : SSet.{u}) :
    (Δ[1] : SSet.{u}) ◁ leftCylinderEndpoint 1 K ≫ prism K = SSet.stdSimplex.δ 0 ▷ K :=
  hom_ext_triangle (by simp [prism, leftCylinderEndpoint]) fun _ _ _ => rfl

/-! ### The pointed simplex in the quasicategory of arrows -/

private theorem uncurry_const_arrowVertexOfEdge {K : SSet.{u}} (g : SSet.Edge x y) :
    uncurry (SSet.const (arrowVertexOfEdge g) : K ⟶ _) =
      fst _ _ ≫ SSet.yonedaEquiv.symm g.edge := by
  rw [arrowVertexOfEdge_eq]
  exact uncurry_const_functionSpaceVertexEquiv _

section Family

variable {K : SSet.{u}} {g : SSet.Edge y z} {H : (Δ[2] : SSet.{u}) ⊗ K ⟶ C}

/-- A family of triangles gives a family of maps from the identity of `x` to `g` in the
quasicategory of arrows. -/
private noncomputable def arrowFamily
    (h₂ : leftCylinderEndpoint 0 K ≫ SSet.stdSimplex.δ 2 ▷ K ≫ H = SSet.const x)
    (h₀ : SSet.stdSimplex.δ 0 ▷ K ≫ H = fst _ _ ≫ SSet.yonedaEquiv.symm g.edge) :
    K ⟶ cylinderMappingFiber (arrowVertexOfEdge (SSet.Edge.id x)) (arrowVertexOfEdge g) :=
  (cylinderMappingFiberHomEquiv _ _).symm ⟨curry (prism K ≫ H), by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_const_arrowVertexOfEdge,
      yonedaEquiv_symm_id_edge, ← Category.assoc, whiskerLeft_endpoint_zero_comp_prism,
      Category.assoc, Category.assoc, h₂, SSet.comp_const, SSet.comp_const], by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_const_arrowVertexOfEdge,
      ← Category.assoc, whiskerLeft_endpoint_one_comp_prism, h₀]⟩

variable (h₂ : leftCylinderEndpoint 0 K ≫ SSet.stdSimplex.δ 2 ▷ K ≫ H = SSet.const x)
    (h₀ : SSet.stdSimplex.δ 0 ▷ K ≫ H = fst _ _ ≫ SSet.yonedaEquiv.symm g.edge)

private theorem homEquiv_arrowFamily :
    (cylinderMappingFiberHomEquiv _ _ (arrowFamily h₂ h₀)).val = curry (prism K ≫ H) := by
  rw [arrowFamily, Equiv.apply_symm_apply]

private theorem homEquiv_comp_arrowFamily {L : SSet.{u}} (k : L ⟶ K) :
    (cylinderMappingFiberHomEquiv _ _ (k ≫ arrowFamily h₂ h₀)).val =
      curry (prism L ≫ (Δ[2] : SSet.{u}) ◁ k ≫ H) := by
  rw [cylinderMappingFiberHomEquiv_naturality, homEquiv_arrowFamily, ← curry_natural_left,
    ← Category.assoc, prism_naturality, Category.assoc]

private theorem homEquiv_arrowFamily_comp (i : Fin 2) {a b : C _⦋0⦌} (ha hb) :
    (cylinderMappingFiberHomEquiv a b
      (arrowFamily h₂ h₀ ≫ mappingFiberMap (arrowEndpoint C i) ha hb)).val =
        leftCylinderEndpoint i (Δ[1] ⊗ K) ≫ prism K ≫ H := by
  rw [homEquiv_comp_mappingFiberMap, homEquiv_arrowFamily, curry_arrowEndpoint]

end Family

private theorem ι_comp_map {X : SSet.{u}} {o : X _⦋0⦌} (β : X.PtSimplex n o) :
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ β.map = SSet.const o := by
  rw [β.comm]
  rfl

/-- Let `γ` be a composite of the pointed simplex `β` with the edge `g`, in positive degree. Then
`β` and `γ` are the images of one pointed simplex under evaluation at the two ends of arrows. This
simplex lies in the mapping space from the identity of `x` to `g` in the simplicial set of
arrows. -/
theorem IsPointedComposite.exists_ptSimplex {o : (cylinderMappingFiber x y) _⦋0⦌}
    {o' : (cylinderMappingFiber x z) _⦋0⦌} {β : (cylinderMappingFiber x y).PtSimplex (n + 1) o}
    {g : SSet.Edge y z} {γ : (cylinderMappingFiber x z).PtSimplex (n + 1) o'}
    (h : IsPointedComposite β g γ) :
    let M := cylinderMappingFiber (arrowVertexOfEdge (SSet.Edge.id x)) (arrowVertexOfEdge g)
    let e₀ : M ⟶ cylinderMappingFiber x y := mappingFiberMap (arrowEndpoint C 0)
      (arrowVertexOfEdge_endpoint_zero _) (arrowVertexOfEdge_endpoint_zero g)
    let e₁ : M ⟶ cylinderMappingFiber x z := mappingFiberMap (arrowEndpoint C 1)
      (arrowVertexOfEdge_endpoint_one _) (arrowVertexOfEdge_endpoint_one g)
    ∃ (O : M _⦋0⦌) (p : M.PtSimplex (n + 1) O) (k₀ : e₀.app _ O = o) (k₁ : e₁.app _ O = o'),
      p.pushforward' e₀ o k₀ = β ∧ p.pushforward' e₁ o' k₁ = γ := by
  intro M e₀ e₁
  obtain ⟨H, hβ, hg, hγ, T, hT⟩ := h
  let w := arrowFamily (x := x) (by rw [hβ]; exact (cylinderMappingFiberHomEquiv x y β.map).2.1) hg
  let j := (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
  have hw₀ : w ≫ e₀ = β.map := mappingFiber_hom_ext (by
    rw [homEquiv_arrowFamily_comp, ← Category.assoc, endpoint_zero_comp_prism, hβ])
  have hw₁ : w ≫ e₁ = γ.map := mappingFiber_hom_ext (by
    rw [homEquiv_arrowFamily_comp, ← Category.assoc, endpoint_one_comp_prism, hγ])
  let v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryLastVertex n
  have hj : j ≫ w = SSet.const ((j ≫ w).app _ v) := by
    have key (r : (∂Δ[n + 1] : SSet.{u}) ⟶ ∂Δ[n + 1]) :
        (cylinderMappingFiberHomEquiv _ _ ((r ≫ j) ≫ w)).val =
          curry (prism _ ≫ fst _ _ ≫ T) := by
      rw [homEquiv_comp_arrowFamily, MonoidalCategory.whiskerLeft_comp, Category.assoc, hT,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    rw [← SSet.const_comp]
    refine mappingFiber_hom_ext ?_
    have h₁ := key (𝟙 _)
    have h₂ := key (SSet.const v)
    rw [Category.id_comp] at h₁
    rw [Category.assoc] at h₂
    rw [h₁, h₂]
  have hO {X : SSet.{u}} {o : X _⦋0⦌} (β : X.PtSimplex (n + 1) o) {e : M ⟶ X}
      (hw : w ≫ e = β.map) : e.app _ ((j ≫ w).app _ v) = o := by
    have := congrArg (fun f => f.app (op ⦋0⦌) v) (ι_comp_map β)
    rw [← hw] at this
    exact this.trans (by simp)
  exact ⟨_, ⟨w, hj⟩, hO β hw₀, hO γ hw₁, SSet.RelativeMorphism.ext hw₀,
    SSet.RelativeMorphism.ext hw₁⟩

/-! ### Degree zero -/

private theorem edge_interval_eq
    (e : SSet.Edge (X := (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 0)
      (SSet.stdSimplex.obj₀Equiv.symm 1)) : e.edge = SSet.yonedaEquiv (𝟙 _) := by
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  fin_cases i
  · have h := congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ => SSet.stdSimplex.asOrderHom v 0) e.src_eq
    exact h
  · have h := congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ => SSet.stdSimplex.asOrderHom v 0) e.tgt_eq
    exact h

/-- The identity of `Δ[1]` as a family of arrows with one member. -/
private noncomputable def intervalFamily (K : SSet.{u}) :
    K ⟶ cylinderMappingFiber (X := (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 0)
      (SSet.stdSimplex.obj₀Equiv.symm 1) :=
  (cylinderMappingFiberHomEquiv _ _).symm ⟨fst _ _, CartesianMonoidalCategory.lift_fst _ _,
    CartesianMonoidalCategory.lift_fst _ _⟩

private theorem const_intervalFamily (K : SSet.{u}) :
    (SSet.const (SSet.yonedaEquiv (intervalFamily Δ[0])) : K ⟶ _) = intervalFamily K := by
  rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from K), ← SSet.yonedaEquiv_symm_zero,
    Equiv.symm_apply_apply]
  apply mappingFiber_hom_ext
  rw [cylinderMappingFiberHomEquiv_naturality, intervalFamily, intervalFamily,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, CartesianMonoidalCategory.whiskerLeft_fst]

/-- A constant family of arrows is given by the edge of the vertex. -/
theorem homEquiv_const {K : SSet.{u}} (v : (cylinderMappingFiber x y) _⦋0⦌) :
    (cylinderMappingFiberHomEquiv x y (SSet.const v : K ⟶ _)).val =
      fst _ _ ≫ SSet.yonedaEquiv.symm (cylinderMappingFiberVertexEquiv x y v).edge := by
  let e := cylinderMappingFiberVertexEquiv x y v
  let m := SSet.yonedaEquiv.symm e.edge
  have h₀ : m.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = x := by
    have := congrArg SSet.yonedaEquiv e.δ_one_yonedaEquiv_symm
    rwa [SSet.stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const] at this
  have h₁ : m.app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = y := by
    have := congrArg SSet.yonedaEquiv e.δ_zero_yonedaEquiv_symm
    rwa [SSet.stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const] at this
  have hv : (mappingFiberMap m h₀ h₁).app _ (SSet.yonedaEquiv (intervalFamily Δ[0])) = v := by
    apply (cylinderMappingFiberVertexEquiv x y).injective
    apply SSet.Edge.ext
    rw [vertexEquiv_mappingFiberMap, edge_interval_eq, ← SSet.yonedaEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply]
  rw [← hv, ← SSet.const_comp, const_intervalFamily, homEquiv_comp_mappingFiberMap, intervalFamily,
    Equiv.apply_symm_apply, hv]

private theorem lift_comp_homEquiv {o : (cylinderMappingFiber x y) _⦋0⦌}
    (β : (cylinderMappingFiber x y).PtSimplex 0 o) :
    CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
        (cylinderMappingFiberHomEquiv x y β.map).val =
      SSet.yonedaEquiv.symm
        (cylinderMappingFiberVertexEquiv x y (SSet.yonedaEquiv β.map)).edge := by
  conv_lhs => rw [β.map_eq_const_equiv₀, homEquiv_const,
    CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  rfl

/-- In degree zero the composites of pointed simplices are the composites in the homotopy
category. -/
theorem IsPointedComposite.homMk_comp {o : (cylinderMappingFiber x y) _⦋0⦌}
    {o' : (cylinderMappingFiber x z) _⦋0⦌} {β : (cylinderMappingFiber x y).PtSimplex 0 o}
    {g : SSet.Edge y z} {γ : (cylinderMappingFiber x z).PtSimplex 0 o'}
    (h : IsPointedComposite β g γ) :
    SSet.HomotopyCategory.homMk
        (cylinderMappingFiberVertexEquiv x y (SSet.yonedaEquiv β.map)) ≫
        SSet.HomotopyCategory.homMk g =
      SSet.HomotopyCategory.homMk
        (cylinderMappingFiberVertexEquiv x z (SSet.yonedaEquiv γ.map)) := by
  obtain ⟨H, hβ, hg, hγ, -⟩ := h
  let q (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[0] :=
    CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
  have hq (i : Fin 3) : SSet.stdSimplex.δ i ≫ q 2 ≫ H =
      q 1 ≫ SSet.stdSimplex.δ i ▷ (Δ[0] : SSet.{u}) ≫ H := by
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  have key (i : Fin 3) {e : C _⦋1⦌}
      (h : q 1 ≫ SSet.stdSimplex.δ i ▷ (Δ[0] : SSet.{u}) ≫ H = SSet.yonedaEquiv.symm e) :
      C.δ i (SSet.yonedaEquiv (q 2 ≫ H)) = e := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hq, h, Equiv.apply_symm_apply]
  refine SSet.HomotopyCategory.homMk_comp_homMk (.mk (SSet.yonedaEquiv (q 2 ≫ H))
    (key 2 ?_) (key 0 ?_) (key 1 ?_))
  · rw [hβ]
    exact lift_comp_homEquiv β
  · rw [hg, ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
  · rw [hγ]
    exact lift_comp_homEquiv γ

end HigherAlgebra.Quasicategories
