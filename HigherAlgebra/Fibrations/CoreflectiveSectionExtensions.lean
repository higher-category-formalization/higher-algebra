module

public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter2.CocartesianEdges
import HigherAlgebra.Fibrations.EdgeHomotopies
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Limits.SquareDiagonal
import HigherAlgebra.Nerve.ReflectionRetraction
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.SimplicialSet.JointlySurjectiveFamily

/-!
# Extending sections from a coreflective part of the base

Let `h` be a homotopy of maps `K ⟶ K` from `r` to the identity such that `h ≫ r` is constant. The
main example is the nerve of a category with a coreflective full subcategory `A`: here `r` is the
coreflection, and the edge `c x` of `h` at an object `x` is the counit.

Let `R` be a simplicial subset of `K` that contains the image of `r` and is preserved by `h`, for
example the nerve of `A`. Let `q : E ⟶ S` be a coCartesian fibration and `b : K ⟶ S` a map. We show
that maps `F : R ⟶ E` over `b` that send each edge `c x` in `R` to a coCartesian edge extend to maps
`K ⟶ E` with the same property, also in families and relative to a given extension over a part of
the parameters. For nerves, the extensions are relative left Kan extensions.

`HigherAlgebra.Quasicategory.exists_categoricalEquivalence_cocartesianRestriction` compares whole
simplicial sets of sections along a retract. The results here also fix the sections on a second
part of `K`, and they give trivial Kan fibrations on strict fibers.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

open Quasicategory Limits

variable {K E S : SSet.{u}} {q : E ⟶ S}

private theorem isCocartesianEdge_const [E.Quasicategory] [S.Quasicategory] [InnerFibration q]
    (x : E _⦋0⦌) : IsCocartesianEdge q (SSet.const x) := by
  have : IsIso (HomotopyCategory.homMk (Edge.id x)) := by
    rw [HomotopyCategory.homMk_id]
    infer_instance
  have h : SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x :=
    SSet.yonedaEquiv.symm_apply_eq.2
      (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ E.map f.op x) (Subsingleton.elim _ _))
  exact h ▸ isCocartesianEdge_of_isIso_homMk q (Edge.id x)

/-- If the other three sides of a square are coCartesian, then so is the last one. -/
private theorem isCocartesianEdge_right [E.Quasicategory] [S.Quasicategory] [InnerFibration q]
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E}
    (h : IsCocartesianEdge q (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ σ))
    (h' : ∀ i : Fin 2, IsCocartesianEdge q
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ σ)) :
    IsCocartesianEdge q (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ σ) := by
  obtain ⟨a, b, d, e, hσ⟩ := exists_isSquareWithSides σ
  obtain ⟨c, ⟨s⟩, ⟨t⟩, -⟩ := exists_diagonal_of_isSquareWithSides hσ
  refine (congrArg (IsCocartesianEdge q) hσ.right).mp ?_
  refine (isCocartesianEdge_iff_of_compStruct t
    ((congrArg (IsCocartesianEdge q) hσ.top).mpr (h' 0))).2 ?_
  exact (isCocartesianEdge_iff_of_compStruct s ((congrArg (IsCocartesianEdge q) hσ.left).mpr h)).1
    ((congrArg (IsCocartesianEdge q) hσ.bottom).mpr (h' 1))

section

variable {R : K.Subcomplex} {ρ : K ⟶ (R : SSet.{u})} {h : K ⊗ Δ[1] ⟶ K}

/-- The homotopy `h` with parameters in `L`. -/
private noncomputable abbrev family (h : K ⊗ Δ[1] ⟶ K) (L : SSet.{u}) : (K ⊗ L) ⊗ Δ[1] ⟶ K ⊗ L :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ h) (fst _ _ ≫ snd _ _)

/-- Let `H` be a homotopy with coCartesian edges that starts at a family pulled back along `ρ`. The
end of `H` sends the edges of `h` to coCartesian edges. -/
private theorem isCocartesianEdge_end [E.Quasicategory] [S.Quasicategory] [InnerFibration q]
    (hρ : h ≫ ρ = fst _ _ ≫ ρ) {L : SSet.{u}} {ψ : (R : SSet.{u}) ⊗ L ⟶ E} {H : (K ⊗ L) ⊗ Δ[1] ⟶ E}
    (hH : ι₀ ≫ H = ρ ▷ L ≫ ψ)
    (hV : ∀ v : (K ⊗ L) _⦋0⦌, IsCocartesianEdge q (lift (SSet.const v) (𝟙 _) ≫ H))
    (t : L _⦋0⦌) (x : K _⦋0⦌) : IsCocartesianEdge q
      ((lift (SSet.const x) (𝟙 _) ≫ h) ≫ lift (𝟙 K) (SSet.const t) ≫ ι₁ ≫ H) := by
  obtain ⟨c, hc⟩ : ∃ c : (Δ[1] : SSet.{u}) ⟶ K, c = lift (SSet.const x) (𝟙 _) ≫ h := ⟨_, rfl⟩
  have hcρ : c ≫ ρ = SSet.const (ρ.app _ x) := by
    rw [hc, Category.assoc, hρ, lift_fst_assoc, SSet.const_comp]
  rw [← hc]
  let g : (Δ[1] : SSet.{u}) ⟶ K ⊗ L := lift c (SSet.const t)
  have key := isCocartesianEdge_right (q := q) (σ := g ▷ Δ[1] ≫ H) ?_ fun j ↦ ?_
  · refine (congrArg (IsCocartesianEdge q) ?_).mp key
    exact (Category.assoc _ _ _).symm
  · have e₁ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ g ▷ Δ[1] ≫ H =
        g ≫ ι₀ ≫ H := rfl
    obtain ⟨y, e₂⟩ : ∃ y : ((R : SSet.{u}) ⊗ L) _⦋0⦌, g ≫ ρ ▷ L = SSet.const y :=
      ⟨(ρ.app _ x, t), by
      rw [lift_whiskerRight, hcρ]
      rfl⟩
    rw [e₁, hH, ← Category.assoc, e₂, SSet.const_comp]
    exact isCocartesianEdge_const _
  · have e : lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ g ▷ Δ[1] ≫ H =
        lift (SSet.const (g.app _ (stdSimplex.obj₀Equiv.symm j))) (𝟙 _) ≫ H := by
      rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
    rw [e]
    exact hV _

/-- A coCartesian edge over the homotopy `h` that starts at a family that is pulled back along
`ρ`. -/
private theorem exists_start_edge (hq : IsCocartesianFibration q) (h₀ : ι₀ ≫ h = ρ ≫ R.ι)
    {b : K ⟶ S} {L : SSet.{u}} {ψ : (R : SSet.{u}) ⊗ L ⟶ E} (hψ : ψ ≫ q = fst _ _ ≫ R.ι ≫ b)
    (v : (K ⊗ L) _⦋0⦌) : ∃ e : (Δ[1] : SSet.{u}) ⟶ E,
      e.app _ (stdSimplex.obj₀Equiv.symm 0) = (ρ ▷ L ≫ ψ).app _ v ∧
        e ≫ q = lift (SSet.const v) (𝟙 _) ≫ family h L ≫ fst _ _ ≫ b ∧
          IsCocartesianEdge q e := by
  obtain ⟨e, he, heq, hec⟩ := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).2
    (lift (SSet.const v) (𝟙 _) ≫ family h L ≫ fst _ _ ≫ b)
    (SSet.const ((ρ ▷ L ≫ ψ).app _ v)) (by
      have e₁ : (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ lift (SSet.const v) (𝟙 _) =
          SSet.const v ≫ ι₀ := by
        rw [comp_lift, SSet.comp_const, Category.comp_id, stdSimplex.δ_one_eq_const]
        rfl
      have e₂ : ι₀ ≫ family h L = (ρ ≫ R.ι) ▷ L := by
        rw [← h₀]
        rfl
      rw [← Category.assoc, e₁, Category.assoc, reassoc_of% e₂, whiskerRight_fst_assoc,
        ← SSet.const_comp, Category.assoc, Category.assoc, hψ, whiskerRight_fst_assoc,
        Category.assoc])
  refine ⟨e, ?_, heq, hec⟩
  have := congrArg SSet.yonedaEquiv he
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
    SSet.yonedaEquiv_const] at this
  exact this

/-- Let `h` be a homotopy of maps `K ⟶ K` from `ρ` to the identity such that `h ≫ ρ` is constant,
and let `R` be a simplicial subset that contains the image of `ρ` and is preserved by `h`. Write
`c x` for the edge of `h` at an object `x`. Let `q` be a coCartesian fibration. A family of maps
over `R` with parameters in `L` that sends each `c x` to a coCartesian edge extends to a family of
maps over `K` with the same property, relative to a given extension over a subcomplex of `L`. -/
theorem exists_extension_of_coreflection [E.Quasicategory] [S.Quasicategory]
    (hq : IsCocartesianFibration q) (h₀ : ι₀ ≫ h = ρ ≫ R.ι) (h₁ : ι₁ ≫ h = 𝟙 K)
    (hρ : h ≫ ρ = fst _ _ ≫ ρ) {k : (R : SSet.{u}) ⊗ Δ[1] ⟶ (R : SSet.{u})}
    (hk : k ≫ R.ι = R.ι ▷ Δ[1] ≫ h) {b : K ⟶ S} {L : SSet.{u}} (T : L.Subcomplex)
    {φ : K ⊗ (T : SSet.{u}) ⟶ E} (hφ : φ ≫ q = fst _ _ ≫ b)
    (hc : ∀ (t : (T : SSet.{u}) _⦋0⦌) (x : K _⦋0⦌), IsCocartesianEdge q
      ((lift (SSet.const x) (𝟙 _) ≫ h) ≫ lift (𝟙 K) (SSet.const t) ≫ φ))
    {ψ : (R : SSet.{u}) ⊗ L ⟶ E} (hψ : ψ ≫ q = fst _ _ ≫ R.ι ≫ b)
    (hd : ∀ (t : L _⦋0⦌) (x : (R : SSet.{u}) _⦋0⦌), IsCocartesianEdge q
      ((lift (SSet.const x) (𝟙 _) ≫ k) ≫ lift (𝟙 _) (SSet.const t) ≫ ψ))
    (w : R.ι ▷ _ ≫ φ = (R : SSet.{u}) ◁ T.ι ≫ ψ) :
    ∃ χ : K ⊗ L ⟶ E, χ ≫ q = fst _ _ ≫ b ∧ K ◁ T.ι ≫ χ = φ ∧ R.ι ▷ L ≫ χ = ψ ∧
      ∀ (t : L _⦋0⦌) (x : K _⦋0⦌), IsCocartesianEdge q
        ((lift (SSet.const x) (𝟙 _) ≫ h) ≫ lift (𝟙 K) (SSet.const t) ≫ χ) := by
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let U := R.unionProd T
  have P := Subcomplex.unionProd.isPushout R T
  let Φ : (U : SSet.{u}) ⟶ E := P.desc φ ψ w
  have hΦ₁ : Subcomplex.unionProd.ι₁ R T ≫ Φ = φ := P.inl_desc _ _ _
  have hΦ₂ : Subcomplex.unionProd.ι₂ R T ≫ Φ = ψ := P.inr_desc _ _ _
  have hU : Subcomplex.range (U.ι ▷ Δ[1] ≫ family h L) ≤ U := by
    rintro n _ ⟨⟨⟨⟨x, l⟩, hx⟩, t⟩, rfl⟩
    refine (Subcomplex.mem_unionProd_iff R T _).2
      (((Subcomplex.mem_unionProd_iff R T _).1 hx).imp id fun hx ↦ ?_)
    let y : ((R : SSet.{u}) ⊗ Δ[1]).obj n := (⟨x, hx⟩, t)
    have e : (R.ι ▷ Δ[1] ≫ h).app n y = (k ≫ R.ι).app n y := by rw [hk]
    exact (congrArg (· ∈ R.obj n) e).mpr (k.app n y).2
  let κ : (U : SSet.{u}) ⊗ Δ[1] ⟶ (U : SSet.{u}) := Subcomplex.lift _ hU
  have hκ : κ ≫ U.ι = U.ι ▷ Δ[1] ≫ family h L := Subcomplex.lift_ι _ _
  have hκ₁ : Subcomplex.unionProd.ι₁ R T ▷ Δ[1] ≫ κ =
      family h (T : SSet.{u}) ≫ Subcomplex.unionProd.ι₁ R T := by
    rw [← cancel_mono U.ι, Category.assoc, hκ, ← comp_whiskerRight_assoc, Category.assoc,
      Subcomplex.unionProd.ι₁_ι]
    rfl
  have hκ₂ : Subcomplex.unionProd.ι₂ R T ▷ Δ[1] ≫ κ =
      family k L ≫ Subcomplex.unionProd.ι₂ R T := by
    rw [← cancel_mono U.ι, Category.assoc, hκ, ← comp_whiskerRight_assoc, Category.assoc,
      Subcomplex.unionProd.ι₂_ι]
    change lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ R.ι ▷ Δ[1] ≫ h) (fst _ _ ≫ snd _ _) = _
    rw [← hk]
    rfl
  have h₀' (X : SSet.{u}) : ι₀ ≫ family h X = (ρ ≫ R.ι) ▷ X := by
    rw [← h₀]
    rfl
  have h₀'' : ι₀ ≫ family k L = (R.ι ≫ ρ) ▷ L := by
    have : ι₀ ≫ k = R.ι ≫ ρ := by
      rw [← cancel_mono R.ι, Category.assoc, hk, ι₀_comp_assoc, h₀, Category.assoc]
    rw [← this]
    rfl
  have h₁' (X : SSet.{u}) : ι₁ ≫ family h X = 𝟙 _ := by
    rw [← id_whiskerRight, ← h₁]
    rfl
  have hκΦ : U.ι ≫ ρ ▷ L ≫ ψ = ι₀ ≫ κ ≫ Φ := by
    apply P.hom_ext
    · rw [Subcomplex.unionProd.ι₁_ι_assoc, ← ι₀_comp_assoc, reassoc_of% hκ₁, hΦ₁,
        reassoc_of% (h₀' (T : SSet.{u})), comp_whiskerRight_assoc, w, whisker_exchange_assoc]
    · rw [Subcomplex.unionProd.ι₂_ι_assoc, ← ι₀_comp_assoc, reassoc_of% hκ₂, hΦ₂,
        reassoc_of% h₀'', comp_whiskerRight_assoc]
  have hΦq : Φ ≫ q = U.ι ≫ fst _ _ ≫ b := by
    apply P.hom_ext
    · rw [reassoc_of% hΦ₁, hφ, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_fst_assoc]
    · rw [reassoc_of% hΦ₂, hψ, Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_fst_assoc]
  have hE (v : (U : SSet.{u}) _⦋0⦌) :
      IsCocartesianEdge q (lift (SSet.const v) (𝟙 _) ≫ κ ≫ Φ) := by
    obtain ⟨⟨x, l⟩, hv⟩ := v
    rcases (Subcomplex.mem_unionProd_iff R T _).1 hv with hl | hx
    · refine (congrArg (IsCocartesianEdge q) ?_).mpr (hc ⟨l, hl⟩ x)
      have : lift (SSet.const (⟨(x, l), hv⟩ : (U : SSet.{u}) _⦋0⦌)) (𝟙 _) =
          lift (SSet.const ((x, ⟨l, hl⟩) : (K ⊗ (T : SSet.{u})) _⦋0⦌)) (𝟙 _) ≫
            Subcomplex.unionProd.ι₁ R T ▷ Δ[1] := by
        rw [lift_whiskerRight]
        rfl
      rw [this, Category.assoc, reassoc_of% hκ₁, hΦ₁]
      rfl
    · refine (congrArg (IsCocartesianEdge q) ?_).mpr (hd l ⟨x, hx⟩)
      have : lift (SSet.const (⟨(x, l), hv⟩ : (U : SSet.{u}) _⦋0⦌)) (𝟙 _) =
          lift (SSet.const ((⟨x, hx⟩, l) : ((R : SSet.{u}) ⊗ L) _⦋0⦌)) (𝟙 _) ≫
            Subcomplex.unionProd.ι₂ R T ▷ Δ[1] := by
        rw [lift_whiskerRight]
        rfl
      rw [this, Category.assoc, reassoc_of% hκ₂, hΦ₂]
      rfl
  obtain ⟨H, hH₀, hHU, hHq, hV⟩ := exists_cocartesian_homotopy (p := q) U (ρ ▷ L ≫ ψ) (κ ≫ Φ)
    (family h L ≫ fst _ _ ≫ b) hκΦ (by
      rw [Category.assoc, hψ, whiskerRight_fst_assoc, reassoc_of% (h₀' L), whiskerRight_fst_assoc,
        Category.assoc]) (by rw [Category.assoc, hΦq, reassoc_of% hκ])
    hE (fun v _ ↦ exists_start_edge hq h₀ hψ v)
  have hχU : U.ι ≫ ι₁ ≫ H = Φ := by
    rw [← ι₁_comp_assoc, hHU, ← Category.assoc]
    refine (congrArg (· ≫ Φ) ?_).trans (Category.id_comp _)
    rw [← cancel_mono U.ι, Category.assoc, hκ, ι₁_comp_assoc, h₁', Category.comp_id,
      Category.id_comp]
  refine ⟨ι₁ ≫ H, ?_, ?_, ?_, fun t x ↦ isCocartesianEdge_end hρ hH₀ hV t x⟩
  · rw [Category.assoc, hHq, reassoc_of% (h₁' L)]
  · rw [← Subcomplex.unionProd.ι₁_ι R T, Category.assoc, hχU, hΦ₁]
  · rw [← Subcomplex.unionProd.ι₂_ι R T, Category.assoc, hχU, hΦ₂]

end

section

variable {C D : Type u} [Category.{u} C] [Category.{u} D] {i : D ⥤ C}

/-- Let `D` be a full subcategory of `C` such that every object of `C` has a universal morphism from
an object of `D`. Then the nerve of `D` is a coreflective part of the nerve of `C`: there is a
homotopy `h` to the identity as in `exists_extension_of_coreflection`, which is constant on the
nerve of `D` and whose edges are universal morphisms. They can be taken in a class `Q` of universal
morphisms that contains the identities. -/
theorem exists_coreflection [i.Full] [i.Faithful] (hi : Function.Injective i.obj)
    (Q : ∀ {z : D} {x : C}, (i.obj z ⟶ x) → Prop) (hu : ∀ x : C, ∃ (z : D) (u : i.obj z ⟶ x), Q u)
    (hid : ∀ d : D, Q (𝟙 (i.obj d)))
    (hQ : ∀ {z : D} {x : C} (u : i.obj z ⟶ x), Q u →
      ∀ y, Function.Bijective fun g : y ⟶ z ↦ i.map g ≫ u) :
    ∃ (ρ : nerve C ⟶ nerve D) (h : nerve C ⊗ Δ[1] ⟶ nerve C), nerveMap i ≫ ρ = 𝟙 _ ∧
      ι₀ ≫ h = ρ ≫ nerveMap i ∧ ι₁ ≫ h = 𝟙 _ ∧ nerveMap i ▷ Δ[1] ≫ h = fst _ _ ≫ nerveMap i ∧
      h ≫ ρ = fst _ _ ≫ ρ ∧ ∀ x : C, ∃ (z : D) (u : i.obj z ⟶ x), Q u ∧
        lift (SSet.const (nerveEquiv.symm x)) (𝟙 _) ≫ h = nerveEdge u := by
  obtain ⟨R, hR⟩ := Nerve.exists_strictReflection i.op
    (fun a b hab ↦ unop_injective (hi (op_injective hab))) (fun u ↦ Q u.unop)
    (fun x ↦ (hu x.unop).imp' op fun z ⟨u, h⟩ ↦ ⟨u.op, h⟩) (fun d ↦ hid d.unop)
    (fun u h y ↦ (Quiver.Hom.opEquiv.bijective.comp (hQ u.unop h y.unop)).comp
      Quiver.Hom.opEquiv.symm.bijective)
  let r : C ⥤ D := R.functor.unop
  let c : r ⋙ i ⟶ 𝟭 C :=
    { app x := (R.unit (op x)).unop
      naturality _ _ f := congrArg Quiver.Hom.unop (R.unitNatTrans.naturality f.op).symm }
  have hir : i ⋙ r = 𝟭 D := by
    have h : i.op ⋙ R.functor = 𝟭 _ :=
      CategoryTheory.Functor.ext (fun d ↦ R.obj_obj d) fun d e f ↦ R.hom_ext <| by
        refine (R.unit_lift _).trans ?_
        have h {a b : Dᵒᵖ} (ha : a = d) (hb : b = e) :
            i.op.map f ≫ eqToHom (congrArg i.op.obj hb.symm) = eqToHom (congrArg i.op.obj ha.symm) ≫
              i.op.map (eqToHom ha ≫ f ≫ eqToHom hb.symm) := by
          subst ha hb
          simp
        rw [R.unit_obj, R.unit_obj]
        exact h (R.obj_obj d) (R.obj_obj e)
    exact congrArg Functor.unop h
  have hc₁ : Functor.whiskerLeft i c = eqToHom (by
      rw [← Functor.assoc, hir, Functor.id_comp, Functor.comp_id]) := by
    ext d
    rw [eqToHom_app]
    exact (congrArg Quiver.Hom.unop (R.unit_obj (op d))).trans (eqToHom_unop _)
  have hc₂ : Functor.whiskerRight c r = eqToHom (by
      rw [Functor.assoc, hir, Functor.id_comp, Functor.comp_id]) := by
    ext x
    rw [eqToHom_app]
    have h : R.functor.map (R.unit (op x)) = eqToHom (R.obj_obj (R.obj (op x))).symm :=
      R.hom_ext ((R.unit_lift _).trans (congrArg (R.unit (op x) ≫ ·)
        ((R.unit_obj _).trans (eqToHom_map i.op (R.obj_obj (R.obj (op x))).symm).symm)))
    exact (congrArg Quiver.Hom.unop h).trans (eqToHom_unop _)
  refine ⟨nerveMap r, nerveNatTransCylinder c, ?_, ι₀_nerveNatTransCylinder c,
    ι₁_nerveNatTransCylinder c, ?_, ?_, fun x ↦ ⟨_, (R.unit (op x)).unop, hR (op x), ?_⟩⟩
  · change nerveMap (i ⋙ r) = _
    rw [hir]
    rfl
  · rw [Nerve.nerveMap_whiskerRight_nerveNatTransCylinder, hc₁, Nerve.nerveNatTransCylinder_eqToHom]
    change _ ≫ nerveMap (i ⋙ r ⋙ i) = _
    rw [← Functor.assoc, hir]
    rfl
  · rw [Nerve.nerveNatTransCylinder_comp_nerveMap, hc₂, Nerve.nerveNatTransCylinder_eqToHom]
    change _ ≫ nerveMap (r ⋙ i ⋙ r) = _
    rw [hir]
    rfl
  · refine SSet.yonedaEquiv.injective ?_
    exact (HigherToposTheory.WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder c
      (nerveEquiv.symm x)).trans (Equiv.apply_symm_apply _ _).symm

end

section

variable {A B L : SSet.{u}}

/-- Maps on two simplicial subsets that meet in one point glue. -/
private theorem exists_glue (i : A ⟶ K) (j : B ⟶ K) [Mono i] [Mono j] (a : A _⦋0⦌) (b : B _⦋0⦌)
    (hab : ∀ (n : ℕ) (x : (Δ[n] : SSet.{u}) ⟶ A) (y : Δ[n] ⟶ B), x ≫ i = y ≫ j →
      x = SSet.const a ∧ y = SSet.const b)
    (g₁ : A ⊗ L ⟶ E) (g₂ : B ⊗ L ⟶ E)
    (w : lift (SSet.const a) (𝟙 L) ≫ g₁ = lift (SSet.const b) (𝟙 L) ≫ g₂) :
    ∃ g : ((Subcomplex.range i ⊔ Subcomplex.range j : K.Subcomplex) : SSet.{u}) ⊗ L ⟶ E,
      (Subcomplex.toRange i ≫ Subcomplex.homOfLE le_sup_left) ▷ L ≫ g = g₁ ∧
        (Subcomplex.toRange j ≫ Subcomplex.homOfLE le_sup_right) ▷ L ≫ g = g₂ := by
  let R : K.Subcomplex := Subcomplex.range i ⊔ Subcomplex.range j
  let i' : A ⟶ (R : SSet.{u}) := Subcomplex.toRange i ≫ Subcomplex.homOfLE le_sup_left
  let j' : B ⟶ (R : SSet.{u}) := Subcomplex.toRange j ≫ Subcomplex.homOfLE le_sup_right
  have hi : i' ≫ R.ι = i := rfl
  have hj : j' ≫ R.ι = j := rfl
  let X (k : Bool) : SSet.{u} := if k then A ⊗ L else B ⊗ L
  let s (k : Bool) : X k ⟶ (R : SSet.{u}) ⊗ L := match k with
    | true => i' ▷ L
    | false => j' ▷ L
  let F (k : Bool) : X k ⟶ E := match k with
    | true => g₁
    | false => g₂
  have hc {n : ℕ} (x : (Δ[n] : SSet.{u}) ⟶ A ⊗ L) (y : Δ[n] ⟶ B ⊗ L)
      (h : x ≫ i' ▷ L = y ≫ j' ▷ L) : x ≫ g₁ = y ≫ g₂ := by
    have h₁ := congrArg (· ≫ fst _ _ ≫ R.ι) h
    have h₂ := congrArg (· ≫ snd _ _) h
    simp only [Category.assoc, whiskerRight_fst_assoc, whiskerRight_snd, hi, hj] at h₁ h₂
    obtain ⟨hx, hy⟩ := hab n (x ≫ fst _ _) (y ≫ fst _ _) (by simpa using h₁)
    have ex : x = (x ≫ snd _ _) ≫ lift (SSet.const a) (𝟙 L) := by
      rw [comp_lift, SSet.comp_const, Category.comp_id, ← hx, lift_comp_fst_snd]
    have ey : y = (y ≫ snd _ _) ≫ lift (SSet.const b) (𝟙 L) := by
      rw [comp_lift, SSet.comp_const, Category.comp_id, ← hy, lift_comp_fst_snd]
    rw [ex, ey, h₂]
    exact congrArg ((y ≫ snd _ _) ≫ ·) w
  have cover (n : ℕ) (x : (Δ[n] : SSet.{u}) ⟶ (R : SSet.{u}) ⊗ L) :
      ∃ (k : Bool) (y : Δ[n] ⟶ X k), y ≫ s k = x := by
    have key {C : SSet.{u}} {c : C ⟶ K} {c' : C ⟶ (R : SSet.{u})} (hc' : c' ≫ R.ι = c)
        (h : SSet.yonedaEquiv (x ≫ fst _ _ ≫ R.ι) ∈ (Subcomplex.range c).obj _) :
        ∃ y : (Δ[n] : SSet.{u}) ⟶ C ⊗ L, y ≫ c' ▷ L = x := by
      obtain ⟨z, hz⟩ := h
      refine ⟨lift (SSet.yonedaEquiv.symm z) (x ≫ snd _ _), ?_⟩
      rw [lift_whiskerRight]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by rw [lift_snd])
      rw [lift_fst, ← cancel_mono R.ι, Category.assoc, hc', Category.assoc]
      apply SSet.yonedaEquiv.injective
      rw [← hz, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hx : SSet.yonedaEquiv (x ≫ fst _ _ ≫ R.ι) ∈ R.obj _ := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv (x ≫ fst _ _)).2
    rcases hx with hx | hx
    · obtain ⟨y, hy⟩ := key hi hx
      exact ⟨true, y, hy⟩
    · obtain ⟨y, hy⟩ := key hj hx
      exact ⟨false, y, hy⟩
  have : Mono i' := mono_of_mono_fac hi
  have : Mono j' := mono_of_mono_fac hj
  have : Mono (i' ▷ L) := inferInstanceAs (Mono ((tensorRight L).map i'))
  have : Mono (j' ▷ L) := inferInstanceAs (Mono ((tensorRight L).map j'))
  obtain ⟨g, hg⟩ := SimplicialSet.exists_desc_of_cover s F cover fun n k l x y h ↦ by
    cases k <;> cases l
    · exact congrArg (· ≫ g₂) ((cancel_mono (j' ▷ L)).1 h)
    · exact (hc y x h.symm).symm
    · exact hc x y h
    · exact congrArg (· ≫ g₁) ((cancel_mono (i' ▷ L)).1 h)
  exact ⟨g, hg true, hg false⟩

/-- Let `q : E ⟶ S` be a coCartesian fibration and `b : K ⟶ S` a map. Let `A` and `B` be simplicial
subsets of `K` that meet in one point. Let `h` be a homotopy from a retraction `ρ` of `K` onto `A`
to the identity that is constant on `A`, preserves `B` and becomes constant after composition with
`ρ`. Write `c x` for the edge of `h` at an object `x` of `K`. Let `t` be a map `B ⟶ E` over `b` that
sends each `c x` in `B` to a coCartesian edge.

Let `Y` be the simplicial set of maps `F` over `b` with a property `P` whose restriction to `B` is
`t` and whose restriction to `A` belongs to a simplicial set `Y₁` of maps with a property `Q` and
with the value of `t` at the common point. If `P F` means that `F` sends each `c x` to a coCartesian
edge and that the restriction of `F` to `A` has the property `Q`, then restriction to `A` is a
trivial Kan fibration `Y ⟶ Y₁`. Here `Y` and `Y₁` are given by their families of maps. -/
theorem trivialKanFibrations_of_coreflection [E.Quasicategory] [S.Quasicategory]
    (hq : IsCocartesianFibration q) {i : A ⟶ K} {j : B ⟶ K} [Mono i] [Mono j] {x₀ : A _⦋0⦌}
    {y₀ : B _⦋0⦌} (hij : ∀ (n : ℕ) (x : (Δ[n] : SSet.{u}) ⟶ A) (y : Δ[n] ⟶ B), x ≫ i = y ≫ j →
      x = SSet.const x₀ ∧ y = SSet.const y₀)
    {ρ : K ⟶ A} {h : K ⊗ Δ[1] ⟶ K} (h₀ : ι₀ ≫ h = ρ ≫ i) (h₁ : ι₁ ≫ h = 𝟙 K)
    (hρ : h ≫ ρ = fst _ _ ≫ ρ) (hA : i ▷ Δ[1] ≫ h = fst _ _ ≫ i)
    {k' : B ⊗ Δ[1] ⟶ B} (hB : k' ≫ j = j ▷ Δ[1] ≫ h) {b : K ⟶ S} {t : B ⟶ E} (ht : t ≫ q = j ≫ b)
    (htc : ∀ y : B _⦋0⦌, IsCocartesianEdge q ((lift (SSet.const y) (𝟙 _) ≫ k') ≫ t))
    {P : (K ⟶ E) → Prop} {Q : (A ⟶ E) → Prop} (hP : ∀ F : K ⟶ E, F ≫ q = b → j ≫ F = t → (P F ↔
      (∀ x : K _⦋0⦌, IsCocartesianEdge q ((lift (SSet.const x) (𝟙 _) ≫ h) ≫ F)) ∧ Q (i ≫ F)))
    {Y Y₁ : SSet.{u}} {ι : Y ⟶ (ihom K).obj E} {κ : Y₁ ⟶ (ihom A).obj E} [Mono ι] [Mono κ]
    (hY : ∀ {T : SSet.{u}} (F : K ⊗ T ⟶ E), (∃ g, g ≫ ι = curry F) ↔
      (F ≫ q = fst _ _ ≫ b ∧ ∀ v : T _⦋0⦌, P (lift (𝟙 _) (SSet.const v) ≫ F)) ∧
        j ▷ T ≫ F = fst _ _ ≫ t ∧ ∃ g, g ≫ κ = curry (i ▷ T ≫ F))
    (hY₁ : ∀ {T : SSet.{u}} (F : A ⊗ T ⟶ E), (∃ g, g ≫ κ = curry F) →
      (F ≫ q = fst _ _ ≫ i ≫ b ∧ ∀ v : T _⦋0⦌, Q (lift (𝟙 _) (SSet.const v) ≫ F)) ∧
        lift (SSet.const x₀) (𝟙 T) ≫ F = SSet.const (t.app _ y₀))
    {f : Y ⟶ Y₁} (hf : f ≫ κ = ι ≫ (pre i).app E) : trivialKanFibrations f := by
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let R : K.Subcomplex := Subcomplex.range i ⊔ Subcomplex.range j
  let i' : A ⟶ (R : SSet.{u}) := Subcomplex.toRange i ≫ Subcomplex.homOfLE le_sup_left
  let j' : B ⟶ (R : SSet.{u}) := Subcomplex.toRange j ≫ Subcomplex.homOfLE le_sup_right
  have hR : Subcomplex.range (R.ι ▷ Δ[1] ≫ h) ≤ R := by
    rintro n _ ⟨⟨⟨x, hx⟩, s⟩, rfl⟩
    rcases hx with ⟨a, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨a, (congrArg (fun g : A ⊗ Δ[1] ⟶ K ↦ g.app _ (a, s)) hA).symm⟩
    · exact Or.inr ⟨k'.app _ (y, s), congrArg (fun g : B ⊗ Δ[1] ⟶ K ↦ g.app _ (y, s)) hB⟩
  let k : (R : SSet.{u}) ⊗ Δ[1] ⟶ (R : SSet.{u}) := Subcomplex.lift _ hR
  have hk : k ≫ R.ι = R.ι ▷ _ ≫ h := Subcomplex.lift_ι _ _
  have hk₁ : i' ▷ _ ≫ k = fst _ _ ≫ i' := by
    rw [← cancel_mono R.ι, Category.assoc, hk, ← comp_whiskerRight_assoc]
    exact hA
  have hk₂ : j' ▷ _ ≫ k = k' ≫ j' := by
    rw [← cancel_mono R.ι, Category.assoc, hk, ← comp_whiskerRight_assoc]
    exact hB.symm
  refine (trivialKanFibrations_iff f).2 fun n ↦ ⟨fun {a d} sq ↦ ?_⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, curry φ = a ≫ ι := ⟨_, curry_uncurry _⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ, curry ψ = d ≫ κ := ⟨_, curry_uncurry _⟩
  have w : i ▷ _ ≫ φ = A ◁ (boundary n).ι ≫ ψ := by
    apply curry_injective
    rw [curry_natural_left, hψ, ← curry_pre_app, hφ, Category.assoc, ← hf, sq.w_assoc]
  obtain ⟨⟨hφ₁, hφ₂⟩, hφ₃, -⟩ := (hY φ).1 ⟨a, hφ.symm⟩
  obtain ⟨⟨hψ₁, hψ₂⟩, hψ₃⟩ := hY₁ ψ ⟨d, hψ.symm⟩
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := exists_glue (L := Δ[n]) i j x₀ y₀ hij ψ (fst _ _ ≫ t)
    (by rw [hψ₃, lift_fst_assoc, SSet.const_comp])
  change i' ▷ _ ≫ Ψ = ψ at hΨ₁
  change j' ▷ _ ≫ Ψ = fst _ _ ≫ t at hΨ₂
  have ext {L Z : SSet.{u}} {g g' : (R : SSet.{u}) ⊗ L ⟶ Z}
      (e₁ : i' ▷ L ≫ g = i' ▷ L ≫ g') (e₂ : j' ▷ L ≫ g = j' ▷ L ≫ g') :
      g = g' := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨⟨x, hx⟩, l⟩
    rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact congrArg (fun k : A ⊗ L ⟶ Z ↦ k.app m (a, l)) e₁
    · exact congrArg (fun k : B ⊗ L ⟶ Z ↦ k.app m (b, l)) e₂
  have over {T : SSet.{u}} {χ : K ⊗ T ⟶ E} (hχ : χ ≫ q = fst _ _ ≫ b) (v : T _⦋0⦌) :
      (lift (𝟙 K) (SSet.const v) ≫ χ) ≫ q = b := by
    rw [Category.assoc, hχ, lift_fst_assoc, Category.id_comp]
  have right {T : SSet.{u}} {χ : K ⊗ T ⟶ E} (hχ : j ▷ T ≫ χ = fst _ _ ≫ t) (v : T _⦋0⦌) :
      j ≫ lift (𝟙 K) (SSet.const v) ≫ χ = t := by
    have : j ≫ lift (𝟙 K) (SSet.const v) = lift (𝟙 _) (SSet.const v) ≫ j ▷ T := by
      rw [comp_lift, lift_whiskerRight, SSet.comp_const, Category.comp_id, Category.id_comp]
    rw [← Category.assoc, this, Category.assoc, hχ, lift_fst_assoc, Category.id_comp]
  have hc (v) (x : K _⦋0⦌) : IsCocartesianEdge q
      ((lift (SSet.const x) (𝟙 _) ≫ h) ≫ lift (𝟙 _) (SSet.const v) ≫ φ) :=
    ((hP _ (over hφ₁ v) (right hφ₃ v)).1 (hφ₂ v)).1 x
  have hd (v : (Δ[n] : SSet.{u}) _⦋0⦌) (x : (R : SSet.{u}) _⦋0⦌) : IsCocartesianEdge q
      ((lift (SSet.const x) (𝟙 _) ≫ k) ≫ lift (𝟙 _) (SSet.const v) ≫ Ψ) := by
    obtain ⟨x, hx⟩ := x
    rcases hx with ⟨a, rfl⟩ | ⟨y, rfl⟩
    · have e : lift (SSet.const (i'.app _ a)) (𝟙 _) ≫ k = SSet.const (i'.app _ a) := by
        have := congrArg (lift (SSet.const a) (𝟙 _) ≫ ·) hk₁
        simpa only [lift_whiskerRight_assoc, SSet.const_comp, lift_fst_assoc,
          Category.id_comp] using this
      refine (congrArg (fun c ↦ IsCocartesianEdge q (c ≫ lift (𝟙 _) (SSet.const v) ≫ Ψ)) e).mpr ?_
      rw [SSet.const_comp]
      exact isCocartesianEdge_const _
    · have hg : lift (SSet.const (j'.app _ y)) (𝟙 _) ≫ k =
          (lift (SSet.const y) (𝟙 _) ≫ k') ≫ j' := by
        have := congrArg (lift (SSet.const y) (𝟙 _) ≫ ·) hk₂
        simpa only [lift_whiskerRight_assoc, SSet.const_comp, Category.assoc] using this
      refine (congrArg (fun c ↦ IsCocartesianEdge q (c ≫ lift (𝟙 _) (SSet.const v) ≫ Ψ)) hg).mpr ?_
      have : j' ≫ lift (𝟙 _) (SSet.const v) ≫ Ψ = t := by
        have h' := congrArg (lift (𝟙 _) (SSet.const v) ≫ ·) hΨ₂
        rw [lift_fst_assoc, Category.id_comp] at h'
        exact h'
      rw [Category.assoc, this]
      exact htc y
  have hΨ : Ψ ≫ q = fst _ _ ≫ R.ι ≫ b := by
    refine ext ?_ ?_
    · rw [reassoc_of% hΨ₁, hψ₁]
      rfl
    · rw [reassoc_of% hΨ₂, ht]
      rfl
  have hφΨ : R.ι ▷ _ ≫ φ = (R : SSet.{u}) ◁ (boundary n).ι ≫ Ψ := by
    refine ext ?_ ?_
    · rw [← whisker_exchange_assoc, hΨ₁, ← w]
      rfl
    · rw [← whisker_exchange_assoc, hΨ₂, whiskerLeft_fst_assoc, ← hφ₃]
      rfl
  obtain ⟨χ, hχ₁, hχ₂, hχ₃, hχ₄⟩ := exists_extension_of_coreflection
    (ρ := ρ ≫ i') (h := h) (k := k) (b := b) (φ := φ) (ψ := Ψ) hq
    (by rw [Category.assoc]; exact h₀) h₁ (by rw [reassoc_of% hρ]) hk (boundary n) hφ₁ hc hΨ hd hφΨ
  have hlm : i ▷ _ ≫ χ = ψ := by
    rw [← hΨ₁, ← hχ₃]
    rfl
  have hpl : j ▷ _ ≫ χ = fst _ _ ≫ t := by
    rw [← hΨ₂, ← hχ₃]
    rfl
  have hχ (v) : P (lift (𝟙 _) (SSet.const v) ≫ χ) := by
    refine (hP _ (over hχ₁ v) (right hpl v)).2 ⟨hχ₄ v, ?_⟩
    have : i ≫ lift (𝟙 K) (SSet.const v) ≫ χ = lift (𝟙 _) (SSet.const v) ≫ ψ := by
      rw [← hlm]
      rfl
    rw [this]
    exact hψ₂ v
  obtain ⟨l, hl⟩ := (hY χ).2 ⟨⟨hχ₁, hχ⟩, hpl, d, by rw [hlm, hψ]⟩
  refine ⟨⟨l, ?_, ?_⟩⟩
  · rw [← cancel_mono ι, Category.assoc, hl, ← curry_natural_left, hχ₂, hφ]
  · rw [← cancel_mono κ, Category.assoc, hf, ← Category.assoc, hl, curry_pre_app, hlm, hψ]

end

end HigherAlgebra.Fibrations
