module

public import HigherAlgebra.Quasicategory.RelativeProduct
public import HigherAlgebra.Quasicategory.RelativelyInitial
public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.FinalObjects
import HigherAlgebra.MarkedSimplicialSet.LeftMarkedAnodyne
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherToposTheory.Chapter3.FinalVertexMarkedPrism
import HigherToposTheory.Chapter3.SimplicialCylinderPrismComparison
import HigherToposTheory.Chapter4.PointwiseKanExtensionAdjunction
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# Relatively final objects

Let `p : X ⟶ S`. An object `x` of `X` is final relative to `p` if every simplex of positive
dimension of `S` whose boundary is lifted to `X` with last vertex `x` lifts to `X`, compatibly with
the lift of the boundary (`IsRelativelyFinal`). For maps to a point these are the final objects. The
dual condition, with the first vertex, describes relatively initial objects
(`HigherToposTheory.isRelativeInitialVertex_iff_boundary`).

* An object is final relative to `p` if and only if it is a product relative to `p` of the empty
  family (`isRelativeProduct_iff_isRelativelyFinal`).
* Relatively final objects are stable under base change (`IsRelativelyFinal.of_isPullback`). Two of
  them with the same image are equivalent (`IsRelativelyFinal.exists_invStruct`).
* If all objects of `X` are final relative to `p` and `p` is surjective on objects, then `p` has the
  lifting property against all inclusions `∂Δ[n] ⟶ Δ[n]`
  (`hasLiftingProperty_boundary_of_isRelativelyFinal`).
* Suppose that `S₁ ⟶ S` is the inclusion of a reflective part, in the sense that a homotopy moves
  `S` into `S₁`. If this homotopy has coCartesian lifts and the restriction of `p` to `S₁` has the
  lifting property against the inclusions `∂Δ[n + 1] ⟶ Δ[n + 1]`, then the objects of `X` over `S₁`
  are final relative to `p` (`isRelativelyFinal_of_isPullback`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCartesianEdge IsCocartesianEdge)
open HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S : SSet.{u}} (p : X ⟶ S)

/-- The object `x` of `X` is final relative to `p : X ⟶ S`: simplices of positive dimension of `S`
lift to `X` if the lift is prescribed on the boundary and sends the last vertex to `x`. -/
@[expose] def IsRelativelyFinal (x : X _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (a : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (s : Δ[n + 1] ⟶ S), a ≫ p = ∂Δ[n + 1].ι ≫ s →
    a.app (op ⦋0⦌) (boundaryLastVertex n) = x → ∃ l : Δ[n + 1] ⟶ X, ∂Δ[n + 1].ι ≫ l = a ∧ l ≫ p = s

variable {p}

/-! ### Cylinders of coCartesian edges -/

/-- The edges of `S` that have coCartesian lifts with every given source. -/
private def liftableEdges (p : X ⟶ S) : Set ((Δ[1] : SSet.{u}) ⟶ S) :=
  {e | ∀ x : (Δ[0] : SSet.{u}) ⟶ X, stdSimplex.δ 1 ≫ e = x ≫ p →
    ∃ e' : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ 1 ≫ e' = x ∧ e' ≫ p = e ∧ IsCocartesianEdge p e'}

/-- Let `b` be a homotopy with values in `S` and `a` a lift of its start to `X`. If every edge of
the homotopy has coCartesian lifts, then the homotopy lifts to a homotopy that starts with `a` and
consists of coCartesian edges. -/
private theorem exists_cocartesian_cylinder [InnerFibration p] [S.Quasicategory] {K : SSet.{u}}
    (a : K ⟶ X) (b : K ⊗ Δ[1] ⟶ S) (w : a ≫ p = ι₀ ≫ b)
    (h : ∀ (k : K _⦋0⦌) (x : (Δ[0] : SSet.{u}) ⟶ X),
      stdSimplex.δ 1 ≫ lift (SSet.const k) (𝟙 _) ≫ b = x ≫ p →
        ∃ e : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ 1 ≫ e = x ∧
          e ≫ p = lift (SSet.const k) (𝟙 _) ≫ b ∧ IsCocartesianEdge p e) :
    ∃ c : K ⊗ Δ[1] ⟶ X, ι₀ ≫ c = a ∧ c ≫ p = b ∧
      ∀ k : K _⦋0⦌, IsCocartesianEdge p (lift (SSet.const k) (𝟙 _) ≫ c) := by
  have hc (x : X _⦋0⦌) : IsCocartesianEdge p (SSet.const x) :=
    (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const p x)
  have hS (s : S _⦋0⦌) : SSet.const s ∈ liftableEdges p := fun x hx ↦ by
    obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective x
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.const_comp] at hx
    refine ⟨SSet.const x, by rw [SSet.comp_const, SSet.yonedaEquiv_symm_zero], ?_, hc x⟩
    rw [SSet.const_comp]
    exact congrArg SSet.const (by
      simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hx.symm)
  let S' : HigherToposTheory.MarkedSSet.{u} := ⟨S, liftableEdges p, hS⟩
  let X' : HigherToposTheory.MarkedSSet.{u} :=
    ⟨X, {e | e ≫ p ∈ liftableEdges p ∧ IsCocartesianEdge p e}, fun x ↦
      ⟨by rw [SSet.const_comp]; exact hS _, hc x⟩⟩
  let P : X' ⟶ S' := ⟨p, fun he ↦ he.1⟩
  have hP : leftMarkedAnodyne.rlp P := (leftMarkedAnodyne_rlp_iff P).2
    ⟨‹_›, fun _ ↦ Iff.rfl, fun x e he hx ↦ by
      obtain ⟨e', h₁, h₂, h₃⟩ := he x hx
      exact ⟨e', ⟨h₂ ▸ he, h₃⟩, h₁, h₂⟩⟩
  have hj := leftMarkedAnodyne_whiskerRight (leftMarkedAnodyne_sharp_map
    (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint) (flat.obj K)
  let top : sharp.obj (Δ[0] : SSet.{u}) ⊗ flat.obj K ⟶ X' :=
    snd _ _ ≫ (flatHomEquiv K X').symm a
  let base : sharp.obj (Δ[1] : SSet.{u}) ⊗ flat.obj K ⟶ S' :=
    (β_ _ _).hom ≫ tensorHomOfIsMarked (Y := S') b
      ((isMarkedTensorHom_flat_sharp_iff K S' b).2 fun k x hx ↦ h k x hx)
  have hι : (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ K ≫ (β_ _ _).hom = snd _ _ ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, BraidedCategory.braiding_naturality_left_assoc]
      simp
    · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
  have sq : CommSq top (sharp.map (stdSimplex.δ 1) ▷ flat.obj K) P base := ⟨by
    apply HigherToposTheory.MarkedSSet.hom_ext
    change (snd _ _ ≫ a) ≫ p = stdSimplex.δ 1 ▷ K ≫ (β_ _ _).hom ≫ b
    rw [reassoc_of% hι, Category.assoc, w]⟩
  obtain ⟨l⟩ := ((hP _ hj).sq_hasLift sq).exists_lift
  obtain ⟨m, hm₀, hm₁, hm₂⟩ : ∃ m : Δ[1] ⊗ K ⟶ X, stdSimplex.δ 1 ▷ K ≫ m = snd _ _ ≫ a ∧
      m ≫ p = (β_ _ _).hom ≫ b ∧
        ∀ k : K _⦋0⦌, IsCocartesianEdge p (lift (𝟙 _) (SSet.const k) ≫ m) :=
    ⟨l.l.hom, congrArg Hom.hom l.fac_left, congrArg Hom.hom l.fac_right, fun k ↦
      (l.l.map_mem ((HigherToposTheory.MarkedSSet.mem_tensorObj_marked_iff _ _ _).2
        ⟨trivial, ⟨k, (lift_snd _ _).symm⟩⟩)).2⟩
  refine ⟨(β_ K Δ[1]).hom ≫ m, ?_, by simp [hm₁], fun k ↦ ?_⟩
  · have hβ : ι₀ ≫ (β_ K Δ[1]).hom =
        lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫ stdSimplex.δ 1 ▷ K := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [reassoc_of% hβ, hm₀, lift_snd_assoc, Category.id_comp]
  · have hβ : lift (SSet.const k) (𝟙 _) ≫ (β_ K Δ[1]).hom = lift (𝟙 _) (SSet.const k) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [reassoc_of% hβ]
    exact hm₂ k

/-- A lift of a homotopy on `Δ[n + 1]` that is prescribed on the boundary and at the end extends to
the whole homotopy if the edge over the last vertex is Cartesian and lies over a degenerate edge. -/
private theorem exists_cylinder_extension [InnerFibration p] [S.Quasicategory] {n : ℕ}
    (c : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (t : Δ[n + 1] ⟶ X) (b : Δ[n + 1] ⊗ Δ[1] ⟶ S)
    (hc : c ≫ p = ∂Δ[n + 1].ι ▷ _ ≫ b) (ht : t ≫ p = ι₁ ≫ b) (h : ∂Δ[n + 1].ι ≫ t = ι₁ ≫ c)
    {s : S _⦋0⦌} (hs : lift (SSet.const (boundaryLastVertex n)) (𝟙 _) ≫ c ≫ p = SSet.const s)
    (he' : IsCartesianEdge p (lift (SSet.const (boundaryLastVertex n)) (𝟙 _) ≫ c)) :
    ∃ d : Δ[n + 1] ⊗ Δ[1] ⟶ X, ∂Δ[n + 1].ι ▷ _ ≫ d = c ∧ d ≫ p = b := by
  have hc' (x : X _⦋0⦌) : IsCartesianEdge p (SSet.const x) := by
    rw [HigherToposTheory.isCartesianEdge_iff_shared]
    apply LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct
    refine ⟨(Edge.InvStruct.invStructId x).ofEq ?_⟩
    rw [Edge.mk'_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    rfl
  let S' : HigherToposTheory.MarkedSSet.{u} := flat.obj S
  let X' : HigherToposTheory.MarkedSSet.{u} :=
    ⟨X, {e | e ≫ p ∈ S'.marked ∧ IsCartesianEdge p e}, fun x ↦
      ⟨S'.const_comp_mem x p, hc' x⟩⟩
  let P : X' ⟶ S' := ⟨p, fun he ↦ he.1⟩
  have hP : HigherToposTheory.MarkedSSet.markedAnodyne.rlp P := by
    refine (rlp_markedAnodyne_iff P).2 ⟨‹_›, fun _ ↦ Iff.rfl, ?_⟩
    rintro y _ ⟨z, rfl⟩ hy
    obtain ⟨y, rfl⟩ := SSet.yonedaEquiv.symm.surjective y
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const] at hy
    refine ⟨SSet.const y, X'.const_mem y, ?_, ?_⟩
    · rw [SSet.comp_const, SSet.yonedaEquiv_symm_zero]
    · change SSet.const y ≫ p = _
      rw [SSet.const_comp]
      exact congrArg SSet.const (by
        have := congrArg SSet.yonedaEquiv hy
        change _ = SSet.yonedaEquiv (SSet.const y ≫ p) at this
        rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const, eq_comm] at this)
  let A := boundary.{u} (n + 1)
  have pb := HigherToposTheory.SimplicialCylinderPrismComparison.isPushout_terminalPrism A
  let i := Subcomplex.unionProd.ι₂ A HigherToposTheory.terminalEndpoint
  let glue := pb.desc t c h
  have hi : i ≫ (HigherToposTheory.terminalPrism (n + 1)).ι = A.ι ▷ _ :=
    Subcomplex.unionProd.ι₂_ι _ _
  let v : (Δ[1] : SSet.{u}) ⟶ (A : SSet.{u}) ⊗ Δ[1] :=
    lift (SSet.const (boundaryLastVertex n)) (𝟙 _)
  have hv : v ≫ i ≫ (HigherToposTheory.terminalPrism (n + 1)).ι = finalVertexPrismEdge (n + 1) := by
    rw [hi]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [v, A, Category.assoc, whiskerRight_fst, lift_fst_assoc, finalVertexPrismEdge,
        lift_fst, SSet.const_comp]
      rfl
    · simp [v, finalVertexPrismEdge]
  let top : (finalVertexMarkedPrism (n + 1)).comap (HigherToposTheory.terminalPrism (n + 1)).ι ⟶
      X' :=
    { hom := glue
      map_mem := by
        intro e he
        change e ≫ (HigherToposTheory.terminalPrism (n + 1)).ι = finalVertexPrismEdge (n + 1) ∨
          (∃ x, SSet.const x = e ≫ (HigherToposTheory.terminalPrism (n + 1)).ι) at he
        rcases he with he | ⟨x, hx⟩
        · obtain rfl : e = v ≫ i := (cancel_mono (HigherToposTheory.terminalPrism (n + 1)).ι).1
            (he.trans (by rw [Category.assoc, hv]))
          have h' : (v ≫ i) ≫ glue = v ≫ c := by rw [Category.assoc, pb.inr_desc]
          change (v ≫ i) ≫ glue ∈ X'.marked
          rw [h']
          exact ⟨⟨s, by rw [Category.assoc]; exact hs.symm⟩, he'⟩
        · rw [eq_const_of_comp_eq_const
            (HigherToposTheory.terminalPrism (n + 1)).ι hx.symm]
          exact X'.const_comp_mem _ _ }
  have hb : finalVertexPrismEdge (n + 1) ≫ b = SSet.const s := by
    rw [← hv, hi, Category.assoc, ← hc, hs]
  let base : finalVertexMarkedPrism (n + 1) ⟶ S' :=
    { hom := b
      map_mem := by
        rintro _ (rfl | ⟨x, rfl⟩)
        · exact ⟨s, hb.symm⟩
        · exact S'.const_comp_mem x b }
  have sq : CommSq top (finalVertexMarkedPrismInclusion (n + 1)) P base := ⟨by
    apply HigherToposTheory.MarkedSSet.hom_ext
    change glue ≫ p = (HigherToposTheory.terminalPrism (n + 1)).ι ≫ b
    apply pb.hom_ext
    · rw [pb.inl_desc_assoc, ht,
        HigherToposTheory.SimplicialCylinderPrismComparison.terminalIn_ι_assoc]
    · rw [pb.inr_desc_assoc, hc]
      exact (congrArg (· ≫ b) hi).symm⟩
  obtain ⟨l⟩ := ((hP _ (markedAnodyne_finalVertexMarkedPrismInclusion (n + 1))).sq_hasLift
    sq).exists_lift
  obtain ⟨d, hd, hd'⟩ : ∃ d : Δ[n + 1] ⊗ Δ[1] ⟶ X,
      (HigherToposTheory.terminalPrism (n + 1)).ι ≫ d = glue ∧ d ≫ p = b :=
    ⟨l.l.hom, congrArg Hom.hom l.fac_left, congrArg Hom.hom l.fac_right⟩
  refine ⟨d, ?_, hd'⟩
  rw [← hi, Category.assoc, hd]
  exact pb.inr_desc _ _ _

/-! ### Detecting relatively final objects -/

/-- A coCartesian edge over a degenerate edge is Cartesian. -/
private theorem isCartesianEdge_of_comp_eq_const [S.Quasicategory] [InnerFibration p]
    {e : (Δ[1] : SSet.{u}) ⟶ X} (he : IsCocartesianEdge p e) {s : S _⦋0⦌}
    (hs : e ≫ p = SSet.const s) : IsCartesianEdge p e := by
  rw [HigherToposTheory.isCartesianEdge_iff_shared]
  apply LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct
  refine nonempty_invStruct_of_isCocartesianEdge (p := p) _ ?_
    ⟨(Edge.InvStruct.invStructId s).ofEq ?_⟩
  · rwa [Edge.mk'_edge, Equiv.symm_apply_apply]
  · change _ = p.app _ (SSet.yonedaEquiv e)
    rw [← SSet.yonedaEquiv_comp, hs, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    rfl

/-- The source of the edge `{k} ⊗ Δ[1]` of a cylinder lies at time `0`. -/
theorem δ_one_comp_lift_const_id {K : SSet.{u}} (k : K _⦋0⦌) :
    stdSimplex.δ 1 ≫ (lift (SSet.const k) (𝟙 _) : (Δ[1] : SSet.{u}) ⟶ K ⊗ Δ[1]) =
      SSet.const k ≫ ι₀ := by
  rw [SSet.const_comp]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, SSet.comp_const, SSet.const_comp]
    rfl
  · rw [Category.assoc, lift_snd, Category.comp_id, stdSimplex.δ_one_eq_const, SSet.const_comp]
    rfl

/-- The target of the edge `{k} ⊗ Δ[1]` of a cylinder lies at time `1`. -/
theorem δ_zero_comp_lift_const_id {K : SSet.{u}} (k : K _⦋0⦌) :
    stdSimplex.δ 0 ≫ (lift (SSet.const k) (𝟙 _) : (Δ[1] : SSet.{u}) ⟶ K ⊗ Δ[1]) =
      SSet.const k ≫ ι₁ := by
  rw [SSet.const_comp]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, SSet.comp_const, SSet.const_comp]
    rfl
  · rw [Category.assoc, lift_snd, Category.comp_id, stdSimplex.δ_zero_eq_const, SSet.const_comp]
    rfl

private theorem lift_const_whiskerRight {K L : SSet.{u}} (f : K ⟶ L) (k : K _⦋0⦌) :
    (lift (SSet.const k) (𝟙 _) : (Δ[1] : SSet.{u}) ⟶ K ⊗ Δ[1]) ≫ f ▷ _ =
      lift (SSet.const (f.app (op ⦋0⦌) k)) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]

/-- Let `H` be a homotopy from the identity of `S` to a map with values in `S₁` that is constant on
`S₁`, and suppose that all edges of the homotopy have coCartesian lifts to `X`. If the base change
of `p` to `S₁` has the lifting property for the boundaries of simplices of positive dimension, then
its objects are final relative to `p`. -/
theorem isRelativelyFinal_of_isPullback [S.Quasicategory] [InnerFibration p]
    {S₁ X₁ : SSet.{u}} {i : S₁ ⟶ S} {r : S ⟶ S₁} {H : S ⊗ Δ[1] ⟶ S} (h₀ : ι₀ ≫ H = 𝟙 S)
    (h₁ : ι₁ ≫ H = r ≫ i) (hi : i ▷ _ ≫ H = fst _ _ ≫ i)
    (hH : ∀ x : X _⦋0⦌, ∃ e : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ 1 ≫ e = SSet.const x ∧
      e ≫ p = lift (SSet.const (p.app (op ⦋0⦌) x)) (𝟙 _) ≫ H ∧ IsCocartesianEdge p e)
    {g : X₁ ⟶ X} {p₁ : X₁ ⟶ S₁} (sq : IsPullback g p₁ p i)
    (hp₁ : ∀ n : ℕ, HasLiftingProperty (boundary.{u} (n + 1)).ι p₁) (x : X₁ _⦋0⦌) :
    IsRelativelyFinal p (g.app (op ⦋0⦌) x) := by
  intro n a s ha hx
  have hz : p.app (op ⦋0⦌) (g.app (op ⦋0⦌) x) = i.app (op ⦋0⦌) (p₁.app (op ⦋0⦌) x) :=
    ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) x
  let b : Δ[n + 1] ⊗ Δ[1] ⟶ S := s ▷ _ ≫ H
  obtain ⟨c, hc₀, hc, hc'⟩ := exists_cocartesian_cylinder a (∂Δ[n + 1].ι ▷ _ ≫ b)
    (by rw [ha, ι₀_comp_assoc, ι₀_comp_assoc, h₀, Category.comp_id]) fun k y hy ↦ by
      obtain ⟨y, rfl⟩ := SSet.yonedaEquiv.symm.surjective y
      obtain ⟨e, he₀, he, he'⟩ := hH y
      refine ⟨e, by rw [he₀, SSet.yonedaEquiv_symm_zero], he.trans ?_, he'⟩
      rw [reassoc_of% lift_const_whiskerRight, reassoc_of% lift_const_whiskerRight] at hy ⊢
      rw [reassoc_of% δ_one_comp_lift_const_id, h₀, Category.comp_id, SSet.yonedaEquiv_symm_zero,
        SSet.const_comp] at hy
      have hy' := congrArg SSet.yonedaEquiv hy
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hy'
      rw [hy']
  let a₁ : (∂Δ[n + 1] : SSet.{u}) ⟶ X₁ := sq.lift (ι₁ ≫ c) (∂Δ[n + 1].ι ≫ s ≫ r) (by
    rw [Category.assoc, hc, ι₁_comp_assoc, ι₁_comp_assoc, h₁]
    simp only [Category.assoc])
  have sq₁ : CommSq a₁ ∂Δ[n + 1].ι p₁ (s ≫ r) := ⟨sq.lift_snd _ _ _⟩
  obtain ⟨l⟩ := ((hp₁ n).sq_hasLift sq₁).exists_lift
  have hs : (s.app (op ⦋0⦌) (∂Δ[n + 1].ι.app (op ⦋0⦌) (boundaryLastVertex n))) =
      i.app (op ⦋0⦌) (p₁.app (op ⦋0⦌) x) := by
    rw [← hz, ← hx]
    exact (ConcreteCategory.congr_hom (congr_app ha (op ⦋0⦌)) _).symm
  have hv : lift (SSet.const (boundaryLastVertex n)) (𝟙 _) ≫ c ≫ p =
      SSet.const (i.app (op ⦋0⦌) (p₁.app (op ⦋0⦌) x)) := by
    rw [hc, reassoc_of% lift_const_whiskerRight, reassoc_of% lift_const_whiskerRight, hs,
      ← lift_const_whiskerRight, Category.assoc, hi, lift_fst_assoc, SSet.const_comp]
  obtain ⟨d, hd, hd'⟩ := exists_cylinder_extension c (l.l ≫ g) b hc
    (by rw [Category.assoc, sq.w, reassoc_of% l.fac_right, ι₁_comp_assoc, h₁])
    (by rw [reassoc_of% l.fac_left, sq.lift_fst]) hv
    (isCartesianEdge_of_comp_eq_const (hc' _) (by rw [Category.assoc, hv]))
  refine ⟨ι₀ ≫ d, by rw [← ι₀_comp_assoc, hd, hc₀], ?_⟩
  rw [Category.assoc, hd', ι₀_comp_assoc, h₀, Category.comp_id]

/-- Relatively final objects are stable under base change. -/
theorem IsRelativelyFinal.of_isPullback {S₁ X₁ : SSet.{u}} {i : S₁ ⟶ S} {g : X₁ ⟶ X}
    {p₁ : X₁ ⟶ S₁} (sq : IsPullback g p₁ p i) {x : X₁ _⦋0⦌}
    (h : IsRelativelyFinal p (g.app (op ⦋0⦌) x)) : IsRelativelyFinal p₁ x := by
  rintro n a s ha rfl
  obtain ⟨l, hl, hl'⟩ := h n (a ≫ g) (s ≫ i)
    (by rw [Category.assoc, sq.w, reassoc_of% ha]) rfl
  refine ⟨sq.lift l s hl', sq.hom_ext ?_ ?_, sq.lift_snd _ _ _⟩
  · rw [Category.assoc, sq.lift_fst, hl]
  · rw [Category.assoc, sq.lift_snd, ha]

/-- If all objects are final relative to `p` and `p` is surjective on objects, then `p` has the
lifting property for boundaries of simplices. By `HigherToposTheory.trivialKanFibrations_iff`, this
means that `p` is a trivial Kan fibration. -/
theorem hasLiftingProperty_boundary_of_isRelativelyFinal (h : ∀ x, IsRelativelyFinal p x)
    (h₀ : ∀ s : S _⦋0⦌, ∃ x, p.app (op ⦋0⦌) x = s) (n : ℕ) :
    HasLiftingProperty (boundary.{u} n).ι p := by
  refine ⟨fun {a s} sq ↦ ?_⟩
  cases n with
  | zero =>
    obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective s
    obtain ⟨x, rfl⟩ := h₀ s
    exact ⟨⟨SSet.yonedaEquiv.symm x, boundary.hom_ext₀, SSet.yonedaEquiv_symm_comp _ _⟩⟩
  | succ n =>
    obtain ⟨l, hl, hl'⟩ := h _ n a s sq.w rfl
    exact ⟨⟨l, hl, hl'⟩⟩

/-- Two relatively final objects with the same image are connected by an invertible edge over a
degenerate edge. -/
theorem IsRelativelyFinal.exists_invStruct [InnerFibration p] {x y : X _⦋0⦌}
    (hx : IsRelativelyFinal p x) (hy : IsRelativelyFinal p y)
    (h : p.app (op ⦋0⦌) x = p.app (op ⦋0⦌) y) :
    ∃ k : Edge x y, SSet.yonedaEquiv.symm k.edge ≫ p = SSet.const (p.app (op ⦋0⦌) x) ∧
      Nonempty k.InvStruct := by
  let i : (Δ[0] : SSet.{u}) ⟶ S := SSet.const (p.app (op ⦋0⦌) x)
  let g := pullback.fst p i
  have sq := IsPullback.of_hasPullback p i
  have : (pullback p i).Quasicategory := quasicategory_of_innerFibration (pullback.snd p i)
  have key {z : X _⦋0⦌} (hz : IsRelativelyFinal p z)
      (hz' : p.app (op ⦋0⦌) z = p.app (op ⦋0⦌) x) : ∃ z' : (pullback p i) _⦋0⦌,
        g.app (op ⦋0⦌) z' = z ∧ LeanFormalizations.Quasicategories.IsFinal (pullback p i) z' := by
    let v : (Δ[0] : SSet.{u}) ⟶ pullback p i := pullback.lift (SSet.const z) (𝟙 _) (by
      rw [SSet.const_comp, hz', Category.id_comp])
    have hv : g.app (op ⦋0⦌) (SSet.yonedaEquiv v) = z := by
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
    refine ⟨SSet.yonedaEquiv v, hv, fun n f hf ↦ ?_⟩
    obtain ⟨l, hl, -⟩ := IsRelativelyFinal.of_isPullback sq (x := SSet.yonedaEquiv v)
      (hv.symm ▸ hz) n f (stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _) hf
    exact ⟨l, hl⟩
  obtain ⟨x', hx', hx''⟩ := key hx rfl
  obtain ⟨y', hy', hy''⟩ := key hy h.symm
  obtain ⟨tx⟩ := ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal x').2
    hx'').isTerminal_homotopyCategory
  obtain ⟨ty⟩ := ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal y').2
    hy'').isTerminal_homotopyCategory
  obtain ⟨k, hk⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (tx.uniqueUpToIso ty).hom
  have : IsIso (HomotopyCategory.homMk k) := by
    rw [hk]
    exact (tx.uniqueUpToIso ty).isIso_hom
  obtain ⟨I⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).1 this
  refine ⟨Edge.mk (g.app _ k.edge) ((k.map g).src_eq.trans hx') ((k.map g).tgt_eq.trans hy'), ?_,
    ⟨(I.map g).ofEq rfl⟩⟩
  change SSet.yonedaEquiv.symm (g.app _ k.edge) ≫ p = _
  rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, pullback.condition, ← Category.assoc,
    SSet.comp_const]

/-! ### The empty product -/

/-- The cone point of the boundary of `Δ[n + 1]` is the last vertex. -/
private theorem inr_comp_boundary {n : ℕ}
    {α : HigherToposTheory.simplicialJoin (∂Δ[n] : SSet.{u}) Δ[0] ⟶ ∂Δ[n + 1]}
    (hα : α ≫ ∂Δ[n + 1].ι =
      HigherToposTheory.simplicialJoinBifunctor.map (∂Δ[n].ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (HigherToposTheory.simplicialJoinStdIso n 0).hom) :
    HigherToposTheory.simplicialJoinInr (∂Δ[n] : SSet.{u}) Δ[0] ≫ α =
      SSet.const (boundaryLastVertex n) := by
  apply (cancel_mono ∂Δ[n + 1].ι).1
  rw [Category.assoc, hα, ← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality,
    Category.id_comp, HigherToposTheory.simplicialJoinStdIso_inr, SSet.const_comp]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_map, SSet.yonedaEquiv_const]
  apply stdSimplex.ext
  intro i
  change (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌).toOrderHom i = Fin.last (n + 1)
  rw [AugmentedSimplexCategory.inr'_eval]
  apply Fin.ext
  simp

/-- The inclusion of the empty simplicial set in a point is initial for `x`, relative to `p`, if and
only if `x` is final relative to `p`. -/
private theorem isRelativelyInitial_iff_isRelativelyFinal {A B : SSet.{u}} (hA : IsInitial A)
    (e : Δ[0] ≅ B) {k : A ⟶ B} {d : B ⟶ X} {x : X _⦋0⦌} (hd : e.hom ≫ d = SSet.const x) :
    IsRelativelyInitial p k d ↔ IsRelativelyFinal p x := by
  let J := HigherToposTheory.simplicialJoinBifunctor.{u}
  have hJ {K K' L L' M M' : SSet.{u}} (f : K ⟶ L) (g : L ⟶ M) (f' : K' ⟶ L') (g' : L' ⟶ M') :
      J.map (f ×ₘ f') ≫ J.map (g ×ₘ g') = J.map ((f ≫ g) ×ₘ (f' ≫ g')) :=
    (J.map_comp _ _).symm
  have hJ₁ (K K' : SSet.{u}) : J.map (𝟙 K ×ₘ 𝟙 K') = 𝟙 _ := J.map_id _
  have hu (K : SSet.{u}) : IsIso (HigherToposTheory.simplicialJoinInl K A) :=
    (HigherToposTheory.simplicialJoinRightUnitIso hA K).isIso_hom
  have hl {K L : SSet.{u}} (f : K ⟶ L) {K' L' : SSet.{u}} (f' : K' ⟶ L') :
      HigherToposTheory.simplicialJoinInl K K' ≫ J.map (f ×ₘ f') =
        f ≫ HigherToposTheory.simplicialJoinInl L L' :=
    HigherToposTheory.simplicialJoinInl_naturality f f'
  have hr {K L : SSet.{u}} (f : K ⟶ L) {K' L' : SSet.{u}} (f' : K' ⟶ L') :
      HigherToposTheory.simplicialJoinInr K K' ≫ J.map (f ×ₘ f') =
        f' ≫ HigherToposTheory.simplicialJoinInr L L' :=
    HigherToposTheory.simplicialJoinInr_naturality f f'
  constructor
  · intro h n a s ha hx
    obtain ⟨α, β, pb, hα, hβ, -⟩ :=
      HigherToposTheory.PointwiseKanExtension.exists_rightMappingBoundaryPushout.{u} n
    let t := HigherToposTheory.simplicialJoinStdIso.{u} n 0
    let P : HigherToposTheory.JoinLiftingProblem (boundary.{u} n).ι k p :=
      { left := J.map (𝟙 _ ×ₘ e.inv) ≫ α ≫ a
        right := inv (HigherToposTheory.simplicialJoinInl _ A) ≫ β ≫ a
        base := J.map (𝟙 _ ×ₘ e.inv) ≫ t.hom ≫ s
        w := by
          rw [← cancel_epi (HigherToposTheory.simplicialJoinInl _ A), reassoc_of% hl,
            IsIso.hom_inv_id_assoc, reassoc_of% hl, Category.id_comp, reassoc_of% hl,
            Category.id_comp, reassoc_of% pb.w]
        w_left := by
          rw [reassoc_of% hJ, Category.assoc, Category.assoc, ha, reassoc_of% hα, reassoc_of% hJ]
          simp only [Category.comp_id, Category.id_comp, t]
        w_right := by
          rw [← cancel_epi (HigherToposTheory.simplicialJoinInl _ A), reassoc_of% hl,
            Category.id_comp, reassoc_of% hl, Category.id_comp, Category.assoc,
            IsIso.hom_inv_id_assoc, Category.assoc, ha, reassoc_of% hβ] }
    obtain ⟨m, hm₁, hm₂, hm₃⟩ := h.hasLift _ P (by
      change HigherToposTheory.simplicialJoinInr _ B ≫ J.map (𝟙 _ ×ₘ e.inv) ≫ α ≫ a = d
      rw [reassoc_of% hr, reassoc_of% inr_comp_boundary hα, SSet.const_comp, hx, ← hd,
        Iso.inv_hom_id_assoc])
    refine ⟨t.inv ≫ J.map (𝟙 _ ×ₘ e.hom) ≫ m, pb.hom_ext ?_ ?_, ?_⟩
    · have h₁ : J.map (𝟙 _ ×ₘ e.hom) ≫ J.map ((boundary.{u} n).ι ×ₘ 𝟙 B) ≫ m = α ≫ a := by
        refine (congrArg (J.map (𝟙 _ ×ₘ e.hom) ≫ ·) hm₁).trans ?_
        change J.map _ ≫ J.map (𝟙 _ ×ₘ e.inv) ≫ α ≫ a = _
        rw [reassoc_of% hJ, Iso.hom_inv_id, Category.comp_id, hJ₁, Category.id_comp]
      rw [reassoc_of% hα, Iso.hom_inv_id_assoc, reassoc_of% hJ, ← h₁, reassoc_of% hJ]
      simp only [Category.comp_id, Category.id_comp]
    · have h₁ : HigherToposTheory.simplicialJoinInl _ B ≫ m = β ≫ a := by
        have := congrArg (HigherToposTheory.simplicialJoinInl _ A ≫ ·) hm₂
        change HigherToposTheory.simplicialJoinInl _ A ≫ J.map _ ≫ m =
          HigherToposTheory.simplicialJoinInl _ A ≫ inv _ ≫ β ≫ a at this
        rwa [reassoc_of% hl, Category.id_comp, IsIso.hom_inv_id_assoc] at this
      rw [reassoc_of% hβ, Iso.hom_inv_id_assoc, reassoc_of% hl, Category.id_comp, h₁]
    · rw [Category.assoc, Category.assoc, hm₃]
      change t.inv ≫ J.map _ ≫ J.map (𝟙 _ ×ₘ e.inv) ≫ t.hom ≫ s = s
      rw [reassoc_of% hJ, Iso.hom_inv_id, Category.comp_id, hJ₁, Category.id_comp,
        Iso.inv_hom_id_assoc]
  · intro h
    refine (HigherToposTheory.trivialKanFibrations_iff _).2 fun n ↦ ⟨fun {x' y} sq ↦
      HigherToposTheory.JoinLiftingProblem.hasLift_of_ofOvercategory sq ?_⟩
    have hP := HigherToposTheory.JoinLiftingProblem.inr_ofOvercategory_left sq
    generalize HigherToposTheory.JoinLiftingProblem.ofOvercategory sq = P at hP ⊢
    obtain ⟨α, β, pb, hα, hβ, -⟩ :=
      HigherToposTheory.PointwiseKanExtension.exists_rightMappingBoundaryPushout.{u} n
    let t := HigherToposTheory.simplicialJoinStdIso.{u} n 0
    have w₁ : J.map ((boundary.{u} n).ι ×ₘ 𝟙 A) ≫ P.right = J.map (𝟙 _ ×ₘ k) ≫ P.left := P.w
    have w₂ : J.map ((boundary.{u} n).ι ×ₘ 𝟙 B) ≫ P.base = P.left ≫ p := P.w_left
    have w₃ : J.map (𝟙 _ ×ₘ k) ≫ P.base = P.right ≫ p := P.w_right
    let a : (∂Δ[n + 1] : SSet.{u}) ⟶ X := pb.desc (J.map (𝟙 _ ×ₘ e.hom) ≫ P.left)
      (HigherToposTheory.simplicialJoinInl _ A ≫ P.right) (by
        rw [reassoc_of% hl, Category.id_comp, ← reassoc_of% hl, w₁, reassoc_of% hl,
          Category.id_comp])
    have ha₁ : α ≫ a = J.map (𝟙 _ ×ₘ e.hom) ≫ P.left := pb.inl_desc _ _ _
    have ha₂ : β ≫ a = HigherToposTheory.simplicialJoinInl _ A ≫ P.right := pb.inr_desc _ _ _
    obtain ⟨l, hl₁, hl₂⟩ := h n a (t.inv ≫ J.map (𝟙 _ ×ₘ e.hom) ≫ P.base) (pb.hom_ext
      (by
        rw [reassoc_of% ha₁, reassoc_of% hα, Iso.hom_inv_id_assoc, reassoc_of% hJ, ← w₂,
          reassoc_of% hJ]
        simp only [Category.comp_id, Category.id_comp])
      (by
        rw [reassoc_of% ha₂, reassoc_of% hβ, Iso.hom_inv_id_assoc, reassoc_of% hl,
          Category.id_comp, ← w₃, reassoc_of% hl, Category.id_comp])) (by
        have h₁ := congrArg (· ≫ a) (inr_comp_boundary hα)
        rw [Category.assoc, ha₁, reassoc_of% hr, hP, hd, SSet.const_comp] at h₁
        simpa only [SSet.yonedaEquiv_const] using (congrArg SSet.yonedaEquiv h₁).symm)
    refine ⟨J.map (𝟙 _ ×ₘ e.inv) ≫ t.hom ≫ l, ?_, ?_, ?_⟩
    · change J.map ((boundary.{u} n).ι ×ₘ 𝟙 B) ≫ _ = _
      have h₁ : J.map (𝟙 _ ×ₘ e.inv) ≫ α ≫ a = P.left := by
        rw [ha₁, reassoc_of% hJ, Iso.inv_hom_id, Category.comp_id, hJ₁, Category.id_comp]
      rw [← h₁, ← hl₁, reassoc_of% hα, reassoc_of% hJ, reassoc_of% hJ]
      simp only [Category.comp_id, Category.id_comp, t]
    · change J.map (𝟙 _ ×ₘ k) ≫ _ = _
      rw [← cancel_epi (HigherToposTheory.simplicialJoinInl _ A), ← ha₂, ← hl₁, reassoc_of% hβ,
        reassoc_of% hl, Category.id_comp, reassoc_of% hl, Category.id_comp]
    · rw [Category.assoc, Category.assoc, hl₂, Iso.hom_inv_id_assoc, reassoc_of% hJ,
        Iso.inv_hom_id, Category.comp_id, hJ₁, Category.id_comp]

private theorem isInitial_nerve_discrete (J : Type u) [IsEmpty J] :
    Nonempty (IsInitial (nerve (Discrete J))) := by
  have h (n) : IsEmpty ((nerve (Discrete J)).obj n) := ⟨fun x ↦ isEmptyElim (x.obj 0).as⟩
  exact ⟨IsInitial.ofUniqueHom
    (fun Y ↦ { app n := ↾fun x ↦ ((h n).false x).elim
               naturality n _ _ := by ext x; exact ((h n).false x).elim })
    fun Y f ↦ by ext n x; exact ((h n).false x).elim⟩

/-- An object is a product relative to `p` of the empty family if and only if it is final relative
to `p`. -/
theorem isRelativeProduct_iff_isRelativelyFinal {J : Type u} [IsEmpty J] {x : X _⦋0⦌}
    {f : J → ((Δ[1] : SSet.{u}) ⟶ X)} : IsRelativeProduct p x f ↔ IsRelativelyFinal p x := by
  obtain ⟨hA⟩ := isInitial_nerve_discrete J
  obtain ⟨c, ⟨hc, hc'⟩, -⟩ := existsUnique_discreteCone x f isEmptyElim
  rw [isRelativeProduct_iff hc hc', isRelativeLimitDiagram_iff_isRelativelyInitial]
  exact isRelativelyInitial_iff_isRelativelyFinal hA
    (HigherToposTheory.simplicialJoinRightUnitIso hA Δ[0]) hc

end HigherAlgebra.Quasicategory
