module

public import HigherAlgebra.Monoidal.RelativeTensorFunctor.FiberOneCofinality
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherAlgebra.Operad.InfinityOperad
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation

/-!
# Inert projections `rhoTensSucc`, `etaJ`, and `rhoConeHomotopy`

For every fiber-1 object `Y` and coordinate `j : Fin (eObj Y.obj).1.arity`, constructs the unary
object `tensOneCatObj`, the inert projection `rhoTensSucc Y hY j`, the coordinate restriction
`restrictQFunctor`, the natural inert projection `etaJ`, and the cone homotopy `rhoConeHomotopy`.
-/

@[expose] public section

open CategoryTheory HigherAlgebra HigherToposTheory Limits Opposite SSet
open HigherAlgebra.FinitePointed (IsInert ρ)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Monoidal.RelativeTensorFunctor

noncomputable section

variable {Tens : Type u} [SmallCategory Tens]
  {eObj : Tens ≃ TensObj.{u}}
  {eHom : ∀ x y : Tens, (x ⟶ y) ≃ TensHom (eObj x) (eObj y)}
  {hid : ∀ x : Tens, (eHom x x (𝟙 x)).1 = ((𝟙 (eObj x).1, fun a b ↦ a = b), 𝟙 ⦋(eObj x).2.1⦌)}
  {hcomp : ∀ {x y z : Tens} (f : x ⟶ y) (g : y ⟶ z),
    (eHom x z (f ≫ g)).1 =
      (((eHom x y f).1.1.1 ≫ (eHom y z g).1.1.1,
        fun a b ↦ ∃ p q, (eHom x y f).1.1.1.toFun (some a) = some p ∧
          (eHom x y f).1.1.1.toFun (some b) = some q ∧
          (eHom y z g).1.1.2 p q ∧ (p = q → (eHom x y f).1.1.2 a b)),
       (eHom y z g).1.2 ≫ (eHom x y f).1.2)}

/-- Unary object of `TensSuccCat` in fiber `1` corresponding to `(c₀, c₁)`. -/
def tensOneCatObj (c₀ c₁ : Fin 2) (h : c₀ ≤ c₁) :
    TensSuccCat Tens eObj eHom hid hcomp :=
  ⟨eObj.symm (mkTensOneObj c₀ c₁ h), ⟨1⟩, by
    have hk : (eObj (eObj.symm (mkTensOneObj c₀ c₁ h))).2.1 = 1 :=
      congrArg (fun t ↦ t.2.1) (eObj.apply_symm_apply _)
    exact congrArg (fun m ↦ AsSmall.up.obj (op ⦋m⦌)) hk⟩

theorem eqToHom_simplex_apply {m n : ℕ} (h : m = n) (z : Fin (m + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom z).val = z.val := by
  subst h; rfl

theorem up_map_eqToHom {m n : ℕ} (h : m = n) :
    AsSmall.up.map (eqToHom (congrArg SimplexCategory.mk h)).op =
      eqToHom (congrArg (fun k : ℕ ↦ AsSmall.up.obj (op ⦋k⦌)) h.symm) := by
  subst h; simp

/-- The inert projection `ρ_j : Y ⟶ tensOneCatObj (yC₁ Y hY j) (yC₂ Y hY j)` in `TensSuccCat`. -/
def rhoTensSucc (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) :
    Y ⟶ tensOneCatObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j) := by
  let Yj := tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
    (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)
  have hYj : eObj Yj.obj = mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j) :=
    eObj.apply_symm_apply _
  have hyk : (eObj Y.obj).2.1 = 1 := by have := Y.deg_nat; simp [hY] at this; exact this
  let α : (eObj Y.obj).1 ⟶ (mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)).1 :=
    ρ (eObj Y.obj).1 j
  let le : ULift.{u} (Fin (eObj Y.obj).1.arity) → ULift.{u} (Fin (eObj Y.obj).1.arity) → Prop :=
    fun a b ↦ a = j ∧ b = j
  let lam : (⦋1⦌ : SimplexCategory) ⟶ ⦋(eObj Y.obj).2.1⦌ :=
    eqToHom (congrArg SimplexCategory.mk hyk.symm)
  have hprop : tensHomProp (x := eObj Y.obj) (y := mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j))
      α le lam := by
    refine ⟨⟨fun a b ⟨ha, hb⟩ ↦ ⟨⟨(0 : Fin 1)⟩, by simp [α, ρ, ha]; rfl, by simp [α, ρ, hb]; rfl⟩,
      fun a _ ha ↦ by
        have : a = j := by dsimp [α, ρ] at ha; split_ifs at ha with h; exact Option.some.inj h
        exact ⟨this, this⟩,
      fun _ _ _ ⟨h1, _⟩ ⟨_, h2⟩ ↦ ⟨h1, h2⟩,
      fun _ _ ⟨h1, h2⟩ _ ↦ h1.trans h2.symm,
      fun a b _ ha hb ↦ by
        have h1 : a = j := by dsimp [α, ρ] at ha; split_ifs at ha with h; exact Option.some.inj h
        have h2 : b = j := by dsimp [α, ρ] at hb; split_ifs at hb with h; exact Option.some.inj h
        exact Or.inl ⟨h1, h2⟩⟩, fun k ↦ ?_⟩
    have hk0 : k = ⟨(0 : Fin 1)⟩ := ULift.ext (Fin.eq_zero _)
    subst hk0
    refine ⟨fun hemp ↦ (hemp j (by simp [α, ρ]; rfl)).elim, ?_, ?_, ?_⟩
    · intro i₀ hi₀ _
      have hi : i₀ = j := by dsimp [α, ρ] at hi₀; split_ifs at hi₀ with h; exact Option.some.inj h
      subst hi; apply Fin.ext; exact eqToHom_simplex_apply hyk.symm (yC₁ Y hY i₀)
    · intro i₁ hi₁ _
      have hi : i₁ = j := by dsimp [α, ρ] at hi₁; split_ifs at hi₁ with h; exact Option.some.inj h
      subst hi; apply Fin.ext; exact eqToHom_simplex_apply hyk.symm (yC₂ Y hY i₁)
    · intro i i' _ _ ⟨h1, h2⟩ hne _; exact (hne (h1.trans h2.symm)).elim
  let t : TensHom (eObj Y.obj) (eObj Yj.obj) := tensHomCastBoth rfl hYj ⟨((α, le), lam), hprop⟩
  exact ⟨((eHom _ _).symm t, homOfLE (by rw [hY]; exact le_rfl)), by
    have hdegY : AsSmall.up.obj (op ⦋(eObj Y.obj).2.1⦌) = delta1ToDeltaOp.obj Y.fiber := Y.deg
    have hdegYj : AsSmall.up.obj (op ⦋(eObj Yj.obj).2.1⦌) =
        delta1ToDeltaOp.obj (⟨1⟩ : ULift.{u} (Fin 2)) := Yj.deg
    change AsSmall.up.map ((eHom _ _ ((eHom _ _).symm t)).1.2).op ≫ eqToHom hdegYj =
      eqToHom hdegY ≫ delta1ToDeltaOp.map (homOfLE (by rw [hY]))
    rw [Equiv.apply_symm_apply]
    have hc := tensHomCastBoth_lam rfl hYj ⟨((α, le), lam), hprop⟩
    have hd : delta1ToDeltaOp.map (homOfLE (by rw [hY]) :
        Y.fiber ⟶ (⟨1⟩ : ULift.{u} (Fin 2))) =
        eqToHom (by rw [hY]) := by
      simp [delta1ToDeltaOp, hY]
    rw [hd, eqToHom_trans]
    change AsSmall.up.map t.1.2.op ≫ eqToHom hdegYj =
      eqToHom _ ≫ AsSmall.up.map lam.op at hc
    dsimp only [lam] at hc
    rw [up_map_eqToHom hyk.symm, eqToHom_trans] at hc
    exact hc⟩

private theorem tensHomCastBoth_fin {x x' y y' : TensObj.{u}} (hx : x = x') (hy : y = y')
    (f : TensHom x' y') :
    (tensHomCastBoth hx hy f).1.1.1 =
      eqToHom (congrArg Sigma.fst hx) ≫ f.1.1.1 ≫ eqToHom (congrArg Sigma.fst hy.symm) := by
  subst hx hy; simp [tensHomCastBoth]

theorem rhoTensSucc_fin (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) :
    (tensSuccCatToFin Tens eObj eHom hid hcomp).map (rhoTensSucc Y hY j) =
      ρ (eObj Y.obj).1 j ≫ eqToHom (congrArg (fun t : TensObj.{u} ↦ t.1)
        (eObj.apply_symm_apply (mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j))).symm) := by
  change (eHom _ _ (rhoTensSucc Y hY j).1.1).1.1.1 = _
  dsimp only [rhoTensSucc]
  rw [Equiv.apply_symm_apply]
  refine (tensHomCastBoth_fin rfl _ _).trans ?_
  exact Category.id_comp _

theorem tensOneCatObj_coords (c₀ c₁ : Fin 2) (h : c₀ ≤ c₁) :
    let Z := tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid)
      (hcomp := hcomp) c₀ c₁ h
    ∀ k : ULift.{u} (Fin (eObj Z.obj).1.arity),
      yC₁ Z rfl k = c₀ ∧ yC₂ Z rfl k = c₁ := by
  intro Z k
  have he : eObj Z.obj = mkTensOneObj c₀ c₁ h := eObj.apply_symm_apply _
  have hc : ∀ (t : TensObj.{u}), t = mkTensOneObj c₀ c₁ h →
      ∀ i, (t.2.2.1.1 i).val = c₀.val ∧ (t.2.2.1.2 i).val = c₁.val := by
    rintro _ rfl i
    exact ⟨rfl, rfl⟩
  exact ⟨Fin.ext (hc _ he k).1, Fin.ext (hc _ he k).2⟩

def restrictQIndex (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) :
    MCoords (tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid)
      (hcomp := hcomp) (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)) rfl → MCoords Y hY :=
  fun k ↦ ⟨j, by
    obtain ⟨h₁, h₂⟩ := tensOneCatObj_coords (Tens := Tens) (eObj := eObj) (eHom := eHom)
      (hid := hid) (hcomp := hcomp) _ _ (yC_le Y hY j) k.val
    exact fun he ↦ k.property (h₁.trans (he.trans h₂.symm))⟩

/-- Coordinate restriction of `q : MCoords Y hY → AsSmall SimplexCategoryᵒᵖ` to the unary factor `j`. -/
def restrictQ (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity))
    (q : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) :
    MCoords (tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
      (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)) rfl → AsSmall.{u} SimplexCategoryᵒᵖ :=
  fun k ↦ q (restrictQIndex Y hY j k)
def restrictQFunctor (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) :
    (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) ⥤
      (MCoords (tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
        (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)) rfl → AsSmall.{u} SimplexCategoryᵒᵖ) where
  obj q := restrictQ Y hY j q
  map θ k := θ (restrictQIndex Y hY j k)


abbrev tensCoordinate (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) : TensSuccCat Tens eObj eHom hid hcomp :=
  tensOneCatObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)

section Coordinate
variable (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
  (j : ULift.{u} (Fin (eObj Y.obj).1.arity))
  (q : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ)

theorem tensCoordinate_arity : (eObj (tensCoordinate Y hY j).obj).1.arity = 1 :=
  congrArg (fun t : TensObj.{u} ↦ t.1.arity) (eObj.apply_symm_apply
    (mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)))

theorem tensCoordinate_coords (k : Fin (eObj (tensCoordinate Y hY j).obj).1.arity) :
    yC₁ (tensCoordinate Y hY j) rfl ⟨k⟩ = yC₁ Y hY j ∧
    yC₂ (tensCoordinate Y hY j) rfl ⟨k⟩ = yC₂ Y hY j :=
  tensOneCatObj_coords (Tens := Tens) (eObj := eObj) (eHom := eHom)
    (hid := hid) (hcomp := hcomp) _ _ (yC_le Y hY j) ⟨k⟩

theorem tensCoordinate_block (k : Fin (eObj (tensCoordinate Y hY j).obj).1.arity) :
    blockLen Y hY q j.down =
      blockLen (tensCoordinate Y hY j) rfl (restrictQ Y hY j q) k := by
  obtain ⟨h₁, h₂⟩ := tensCoordinate_coords Y hY j k
  dsimp only [blockLen]
  split_ifs with hm hm' hm'
  · rfl
  · exact (hm' (fun h ↦ hm (h₁.symm.trans (h.trans h₂)))).elim
  · exact (hm (fun h ↦ hm' (h₁.trans (h.trans h₂.symm)))).elim
  · rfl

theorem etaJRaw :
    let Z := tensCoordinate Y hY j
    let x := phiObjTens Y hY q
    let y := phiObjTens Z rfl (restrictQ Y hY j q)
    ∃ t : TensHom x y, IsInert t.1.1.1 ∧ t.1.2 = 𝟙 ⦋2⦌ ∧
      ∀ a b, t.1.1.1.toFun (some a) = some b ↔
        (finSigmaFinEquiv.symm a.down).1 = j.down ∧
        (finSigmaFinEquiv.symm a.down).2.val = (finSigmaFinEquiv.symm b.down).2.val := by
  intro Z x y
  have har : (eObj Z.obj).1.arity = 1 := tensCoordinate_arity Y hY j
  let z : Fin (eObj Z.obj).1.arity := ⟨0, by omega⟩
  have hlen := tensCoordinate_block Y hY j q z
  let α : x.1 ⟶ y.1 :=
    ⟨fun a ↦ a.bind fun k ↦
      let p := finSigmaFinEquiv.symm k.down
      if hp : p.1 = j.down then
        some ⟨finSigmaFinEquiv ⟨z, ⟨p.2.val, by
          exact Nat.lt_of_lt_of_eq p.2.isLt ((congrArg (blockLen Y hY q) hp).trans hlen)⟩⟩⟩
      else none, rfl⟩
  have rel : ∀ a b, α.toFun (some a) = some b ↔
      (finSigmaFinEquiv.symm a.down).1 = j.down ∧
      (finSigmaFinEquiv.symm a.down).2.val = (finSigmaFinEquiv.symm b.down).2.val := by
    intro a b
    dsimp only [α, Option.bind]
    split_ifs with hp
    · constructor
      · intro h
        rw [← Option.some.inj h]
        dsimp only
        rw [Equiv.symm_apply_apply]
        exact ⟨hp, rfl⟩
      · rintro ⟨_, he⟩
        apply congrArg Option.some
        apply ULift.ext
        apply finSigmaFinEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        rcases hh : finSigmaFinEquiv.symm b.down with ⟨k, v⟩
        rw [hh] at he
        have hk : k = z := Fin.ext (by dsimp [z]; omega)
        subst k
        exact Sigma.ext rfl (heq_of_eq (Fin.ext he))
    · simp [hp]
  have inj : ∀ a a' b, α.toFun (some a) = some b → α.toFun (some a') = some b → a = a' := by
    intro a a' b h h'
    obtain ⟨ha, hv⟩ := (rel _ _).1 h
    obtain ⟨ha', hv'⟩ := (rel _ _).1 h'
    apply ULift.ext
    apply finSigmaFinEquiv.symm.injective
    rcases he : finSigmaFinEquiv.symm a.down with ⟨k, t⟩
    rcases he' : finSigmaFinEquiv.symm a'.down with ⟨k', t'⟩
    rw [he] at ha hv
    rw [he'] at ha' hv'
    dsimp only at ha hv ha' hv'
    subst k k'
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (hv.trans hv'.symm)))
  have hi : IsInert α := by
    intro b
    let v := finSigmaFinEquiv.symm b.down
    have hv : v.2.val < blockLen Y hY q j.down := by
      rw [tensCoordinate_block Y hY j q v.1]; exact v.2.isLt
    let a : ULift.{u} (Fin x.1.arity) := ⟨finSigmaFinEquiv ⟨j.down, ⟨v.2.val, hv⟩⟩⟩
    have ha : α.toFun (some a) = some b := by
      apply (rel _ _).2
      dsimp only [a]
      rw [Equiv.symm_apply_apply]
      exact ⟨rfl, rfl⟩
    refine ⟨some a, ha, ?_⟩
    rintro (_ | a') h
    · cases h
    · exact congrArg Option.some (inj _ _ _ h ha)
  let le : ULift.{u} (Fin x.1.arity) → ULift.{u} (Fin x.1.arity) → Prop :=
    fun a b ↦ a = b ∧ ∃ u, α.toFun (some a) = some u
  refine ⟨⟨((α, le), 𝟙 ⦋2⦌), ?_⟩, hi, rfl, rel⟩
  refine ⟨⟨?_, fun a u ha ↦ ⟨rfl, u, ha⟩, ?_, fun _ _ h _ ↦ h.1,
    fun a b u ha hb ↦ Or.inl ⟨inj _ _ _ ha hb, u, ha⟩⟩, ?_⟩
  · rintro a b ⟨rfl, u, ha⟩
    exact ⟨u, ha, ha⟩
  · exact fun _ _ _ h h' ↦ ⟨h.1.trans h'.1, h.2⟩
  intro b
  refine ⟨?_, ?_, ?_, fun _ _ _ _ h hne _ ↦ (hne h.1).elim⟩
  · intro h
    obtain ⟨_ | a, ha, _⟩ := hi b
    · cases ha
    · exact (h a ha).elim
  · intro a ha _
    obtain ⟨hk, hv⟩ := (rel _ _).1 ha
    obtain ⟨h₁, h₂⟩ := tensCoordinate_coords Y hY j (finSigmaFinEquiv.symm b.down).1
    change blockC₁ Z rfl (restrictQ Y hY j q) _ _ = blockC₁ Y hY q _ _
    dsimp only [blockC₁, Z]
    rw [h₁, h₂, hv, hk]
  · intro a ha _
    obtain ⟨hk, hv⟩ := (rel _ _).1 ha
    obtain ⟨h₁, h₂⟩ := tensCoordinate_coords Y hY j (finSigmaFinEquiv.symm b.down).1
    change blockC₂ Z rfl (restrictQ Y hY j q) _ _ = blockC₂ Y hY q _ _
    dsimp only [blockC₂, Z]
    rw [hv]
    rcases he : finSigmaFinEquiv.symm a.down with ⟨k, v⟩
    rw [he] at hk
    dsimp only at hk
    subst k
    by_cases hm : yC₁ Y hY j ≠ yC₂ Y hY j
    · rw [dite_eq_left (fun h ↦ hm (h₁.symm.trans (h.trans h₂))), dite_eq_left hm]
      rfl
    · rw [dite_eq_right (fun h ↦ hm (fun he ↦ h (h₁.trans (he.trans h₂.symm)))),
        dite_eq_right hm, h₂]
def etaJ :
    (phiObj Y hY q).obj ⟶ (phiObj (tensCoordinate Y hY j) rfl (restrictQ Y hY j q)).obj := by
  let Z := tensCoordinate Y hY j
  let t := (etaJRaw Y hY j q).choose
  let h₀ : eObj (phiObj Y hY q).obj.obj = phiObjTens Y hY q := eObj.apply_symm_apply _
  let h₁ : eObj (phiObj Z rfl (restrictQ Y hY j q)).obj.obj =
      phiObjTens Z rfl (restrictQ Y hY j q) := eObj.apply_symm_apply _
  let v := tensHomCastBoth h₀ h₁ t
  refine ⟨((eHom _ _).symm v, 𝟙 (⟨0⟩ : ULift.{u} (Fin 2))), ?_⟩
  have hc := tensHomCastBoth_lam h₀ h₁ t
  have ht : t.1.2 = 𝟙 ⦋2⦌ := (etaJRaw Y hY j q).choose_spec.2.1
  rw [ht, op_id, CategoryTheory.Functor.map_id, Category.comp_id] at hc
  change AsSmall.up.map ((eHom _ _ ((eHom _ _).symm v)).1.2).op ≫ eqToHom _ =
    eqToHom _ ≫ delta1ToDeltaOp.map (𝟙 (⟨0⟩ : ULift.{u} (Fin 2)))
  rw [Equiv.apply_symm_apply, CategoryTheory.Functor.map_id, Category.comp_id]
  exact hc

theorem etaJ_isInert :
    IsInert ((tensSuccCatToFin Tens eObj eHom hid hcomp).map (etaJ Y hY j q)) := by
  have castInert {x x' y y' : TensObj.{u}} (hx : x = x') (hy : y = y')
      (t : TensHom x' y') (hi : IsInert t.1.1.1) :
      IsInert (tensHomCastBoth hx hy t).1.1.1 := by subst hx hy; exact hi
  change IsInert (eHom _ _ (etaJ Y hY j q).1.1).1.1.1
  dsimp only [etaJ]
  rw [Equiv.apply_symm_apply]
  exact castInert _ _ _ (etaJRaw Y hY j q).choose_spec.1

end Coordinate

private def tensCompData {x y z : TensObj.{u}} (f : TensHom x y) (g : TensHom y z) :=
  (f.1.1.1 ≫ g.1.1.1,
    fun a b ↦ ∃ p q, f.1.1.1.toFun (some a) = some p ∧ f.1.1.1.toFun (some b) = some q ∧
      g.1.1.2 p q ∧ (p = q → f.1.1.2 a b))

private theorem tensHomCastSquare {x y z w x' y' z' w' : TensObj.{u}}
    (hx : x = x') (hy : y = y') (hz : z = z') (hw : w = w')
    (f : TensHom x' y') (g : TensHom y' z') (k : TensHom x' w') (l : TensHom w' z')
    (he : tensCompData f g = tensCompData k l) :
    tensCompData (tensHomCastBoth hx hy f) (tensHomCastBoth hy hz g) =
    tensCompData (tensHomCastBoth hx hw k) (tensHomCastBoth hw hz l) := by
  subst hx hy hz hw
  exact he

private theorem inert_eq {x y : FinitePointed.{u}} {f : x ⟶ y} (h : IsInert f)
    {a b : ULift.{u} (Fin x.arity)} {c : ULift.{u} (Fin y.arity)}
    (ha : f.toFun (some a) = some c) (hb : f.toFun (some b) = some c) : a = b :=
  Option.some.inj ((h c).unique ha hb)

/-- Test a square with inert vertical maps by comparing the orders on the surviving blocks. -/
private theorem tensSquare {x y z w : TensObj.{u}}
    (f : TensHom x y) (g : TensHom y z) (k : TensHom x w) (l : TensHom w z)
    (hg : IsInert g.1.1.1) (hk : IsInert k.1.1.1)
    (hα : f.1.1.1 ≫ g.1.1.1 = k.1.1.1 ≫ l.1.1.1)
    (hr : ∀ a b a' b', k.1.1.1.toFun (some a) = some a' →
      k.1.1.1.toFun (some b) = some b' → (f.1.1.2 a b ↔ l.1.1.2 a' b'))
    :
    tensCompData f g = tensCompData k l := by
  refine Prod.ext hα ?_
  funext a b
  apply propext
  have h (c) : g.1.1.1.toFun (f.1.1.1.toFun (some c)) =
      l.1.1.1.toFun (k.1.1.1.toFun (some c)) :=
    congrFun (congrArg Pointed.Hom.toFun hα) (some c)
  have surv (c) (z) (hc : g.1.1.1.toFun (f.1.1.1.toFun (some c)) = some z) :
      ∃ c', k.1.1.1.toFun (some c) = some c' := by
    rw [h] at hc
    cases he : k.1.1.1.toFun (some c) with
    | some c' => exact ⟨_, rfl⟩
    | none =>
      rw [he] at hc
      have heq : (none : Option (ULift.{u} (Fin _))) = some z := l.1.1.1.map_point.symm.trans hc
      cases heq
  constructor
  · rintro ⟨p, q, hp, hq, hle, himp⟩
    obtain ⟨z, hpz, hqz⟩ := g.2.1.1 _ _ hle
    obtain ⟨a', ha'⟩ := surv a z (by rw [hp, hpz])
    obtain ⟨b', hb'⟩ := surv b z (by rw [hq, hqz])
    refine ⟨a', b', ha', hb', (hr _ _ _ _ ha' hb').1 (himp (inert_eq hg hpz hqz)), ?_⟩
    intro he
    subst b'
    rw [inert_eq hk ha' hb']
    exact k.2.1.2.1 _ _ hb'
  · rintro ⟨a', b', ha', hb', hle, _⟩
    have hfab := (hr _ _ _ _ ha' hb').2 hle
    obtain ⟨p, hp, hq⟩ := f.2.1.1 _ _ hfab
    obtain ⟨z, hz, _⟩ := l.2.1.1 _ _ hle
    have hpa := h a
    rw [hp, ha', hz] at hpa
    exact ⟨p, p, hp, hq, g.2.1.2.1 _ _ hpa, fun _ ↦ hfab⟩


private theorem tensSuccHom_ext {X Z : TensSuccCat Tens eObj eHom hid hcomp}
    {u v : X ⟶ Z} (h : (eHom _ _ u.1.1).1.1 = (eHom _ _ v.1.1).1.1) : u = v := by
  apply Subtype.ext
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  apply (eHom _ _).injective
  apply Subtype.ext
  refine Prod.ext h ?_
  have hu := u.2
  have hv := v.2
  rw [Subsingleton.elim u.1.2 v.1.2, ← hv] at hu
  exact congrArg (fun m ↦ (AsSmall.down.map m).unop) ((cancel_mono (eqToHom Z.deg)).1 hu)

private theorem tensSuccSquare {X Y Z W : TensSuccCat Tens eObj eHom hid hcomp}
    (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ W) (l : W ⟶ Z)
    (h : tensCompData (eHom _ _ f.1.1) (eHom _ _ g.1.1) =
      tensCompData (eHom _ _ k.1.1) (eHom _ _ l.1.1)) : f ≫ g = k ≫ l := by
  apply tensSuccHom_ext
  change (eHom _ _ (f.1.1 ≫ g.1.1)).1.1 = (eHom _ _ (k.1.1 ≫ l.1.1)).1.1
  rw [hcomp, hcomp]
  exact h

section Coordinate
variable (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
  (j : ULift.{u} (Fin (eObj Y.obj).1.arity))
  (q : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ)

private theorem etaJRaw_mem (a : ULift.{u} (Fin (phiObjTens Y hY q).1.arity)) :
    (∃ b, (etaJRaw Y hY j q).choose.1.1.1.toFun (some a) = some b) ↔
      (finSigmaFinEquiv.symm a.down).1 = j.down := by
  have h := (etaJRaw Y hY j q).choose_spec.2.2
  refine ⟨fun ⟨b, hb⟩ ↦ ((h a b).1 hb).1, fun ha ↦ ?_⟩
  have har := tensCoordinate_arity Y hY j
  let k : Fin (eObj (tensCoordinate Y hY j).obj).1.arity := ⟨0, by omega⟩
  let p := finSigmaFinEquiv.symm a.down
  have hp := Nat.lt_of_lt_of_eq p.2.isLt
    ((congrArg (blockLen Y hY q) ha).trans (tensCoordinate_block Y hY j q k))
  refine ⟨⟨finSigmaFinEquiv ⟨k, ⟨p.2.val, hp⟩⟩⟩, (h _ _).2 ⟨ha, ?_⟩⟩
  rw [Equiv.symm_apply_apply]

theorem etaJ_comp_phiHom :
    etaJ Y hY j q ≫ phiHom (tensCoordinate Y hY j) rfl (restrictQ Y hY j q) =
      phiHom Y hY q ≫ rhoTensSucc Y hY j := by
  let Z := tensCoordinate Y hY j
  let qj := restrictQ Y hY j q
  let g := eHom _ _ (rhoTensSucc Y hY j).1.1
  have hg : g.1.1.1 = ρ (eObj Y.obj).1 j ≫ eqToHom
      (congrArg (fun t : TensObj.{u} ↦ t.1)
        (eObj.apply_symm_apply (mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j))).symm) :=
    rhoTensSucc_fin Y hY j
  have hi : IsInert g.1.1.1 := by
    have aux {x y z : FinitePointed.{u}} (f : x ⟶ y) (hf : IsInert f) (e : y = z) :
        IsInert (f ≫ eqToHom e) := by subst e; simpa
    exact hg.symm ▸ aux _ (FinitePointed.isInert_ρ _ _) _
  have hsel (a) : (∃ b, g.1.1.1.toFun (some a) = some b) ↔ a = j := by
    have aux {x y z : FinitePointed.{u}} (f : x ⟶ y) (e : y = z) (a) :
        (∃ b, (f ≫ eqToHom e).toFun (some a) = some b) ↔
        (∃ b, f.toFun (some a) = some b) := by subst e; simp
    rw [hg]
    refine (aux _ _ _).trans ?_
    by_cases ha : a = j <;> simp [ρ, ha]
  have hx : eObj (phiObj Y hY q).obj.obj = phiObjTens Y hY q := eObj.apply_symm_apply _
  have hw : eObj (phiObj Z rfl qj).obj.obj = phiObjTens Z rfl qj := eObj.apply_symm_apply _
  symm
  refine tensSuccSquare _ _ _ _ ?_
  dsimp only [phiHom, etaJ]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine tensHomCastSquare hx rfl rfl hw (phiHomTens Y hY q) g (etaJRaw Y hY j q).choose
    (phiHomTens Z rfl qj) (tensSquare _ _ _ _ hi (etaJRaw Y hY j q).choose_spec.1 ?_ ?_)
  · apply Pointed.Hom.ext
    funext a
    cases a with
    | none =>
      exact (g.1.1.1.map_point).trans
        (((etaJRaw Y hY j q).choose.1.1.1 ≫ (phiHomTens Z rfl qj).1.1.1).map_point.symm)
    | some a =>
      let i := ULift.up.{u} (finSigmaFinEquiv.symm a.down).1
      change g.1.1.1.toFun (some i) =
        (phiHomTens Z rfl qj).1.1.1.toFun ((etaJRaw Y hY j q).choose.1.1.1.toFun (some a))
      have h : (∃ b, g.1.1.1.toFun (some i) = some b) ↔
          (∃ b, (etaJRaw Y hY j q).choose.1.1.1.toFun (some a) = some b) :=
        (hsel i).trans ((ULift.ext_iff).trans (etaJRaw_mem Y hY j q a).symm)
      cases h₁ : g.1.1.1.toFun (some i) <;>
        cases h₂ : (etaJRaw Y hY j q).choose.1.1.1.toFun (some a)
      · rfl
      · obtain ⟨_, he⟩ := h.mpr ⟨_, h₂⟩
        cases h₁.symm.trans he
      · obtain ⟨_, he⟩ := h.mp ⟨_, h₁⟩
        cases h₂.symm.trans he
      · have har : (eObj Z.obj).1.arity = 1 := tensCoordinate_arity Y hY j
        have : Subsingleton (ULift.{u} (Fin (eObj Z.obj).1.arity)) := by rw [har]; infer_instance
        exact congrArg Option.some (Subsingleton.elim _ _)
  · intro a b a' b' ha hb
    obtain ⟨ha₁, ha₂⟩ := ((etaJRaw Y hY j q).choose_spec.2.2 _ _).1 ha
    obtain ⟨hb₁, hb₂⟩ := ((etaJRaw Y hY j q).choose_spec.2.2 _ _).1 hb
    have har : (eObj Z.obj).1.arity = 1 := tensCoordinate_arity Y hY j
    have : Subsingleton (Fin (eObj Z.obj).1.arity) := by rw [har]; infer_instance
    exact ⟨fun h ↦ ⟨Subsingleton.elim _ _, ha₂ ▸ hb₂ ▸ h.2⟩,
      fun h ↦ ⟨ha₁.trans hb₁.symm, ha₂.symm ▸ hb₂.symm ▸ h.2⟩⟩

end Coordinate


theorem etaJ_natural (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity))
    {q q' : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ} (θ : q ⟶ q') :
    tensTwoIncl.map (phiMap Y hY θ) ≫ etaJ Y hY j q' =
      etaJ Y hY j q ≫ tensTwoIncl.map
        (phiMap (tensCoordinate Y hY j) rfl ((restrictQFunctor Y hY j).map θ)) := by
  let Z := tensCoordinate Y hY j
  let θ' := (restrictQFunctor Y hY j).map θ
  let f := phiMapTens Y hY θ
  let l := phiMapTens Z rfl θ'
  let g := (etaJRaw Y hY j q').choose
  let k := (etaJRaw Y hY j q).choose
  have hg := (etaJRaw Y hY j q').choose_spec.1
  have hx : eObj (phiObj Y hY q).obj.obj = phiObjTens Y hY q := eObj.apply_symm_apply _
  have hy : eObj (phiObj Y hY q').obj.obj = phiObjTens Y hY q' := eObj.apply_symm_apply _
  have hz : eObj (phiObj Z rfl (restrictQ Y hY j q')).obj.obj =
      phiObjTens Z rfl (restrictQ Y hY j q') := eObj.apply_symm_apply _
  have hw : eObj (phiObj Z rfl (restrictQ Y hY j q)).obj.obj =
      phiObjTens Z rfl (restrictQ Y hY j q) := eObj.apply_symm_apply _
  refine tensSuccSquare _ _ _ _ ?_
  change tensCompData (eHom _ _ ((eHom _ _).symm (tensHomCastBoth hx hy f)))
      (eHom _ _ ((eHom _ _).symm (tensHomCastBoth hy hz g))) =
    tensCompData (eHom _ _ ((eHom _ _).symm (tensHomCastBoth hx hw k)))
      (eHom _ _ ((eHom _ _).symm (tensHomCastBoth hw hz l)))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine tensHomCastSquare hx hy hz hw f g k l ?_
  have hv (r : Fin (eObj Y.obj).1.arity) (s : Fin (eObj Z.obj).1.arity)
      (a : Fin (blockLen Y hY q r)) (b : Fin (blockLen Z rfl (restrictQ Y hY j q) s))
      (hr : r = j.down) (hab : a.val = b.val) :
      (phiMapIdx Y hY θ r a).val = (phiMapIdx Z rfl θ' s b).val := by
    subst r
    obtain ⟨h₁, h₂⟩ := tensCoordinate_coords Y hY j s
    dsimp only [phiMapIdx]
    by_cases hm : yC₁ Y hY j ≠ yC₂ Y hY j
    · rw [dite_eq_left hm, dite_eq_left (fun h ↦ hm (h₁.symm.trans (h.trans h₂)))]
      dsimp only [Fin.val_cast]
      apply congrArg Fin.val
      apply congrArg (cutMap (AsSmall.down.map (θ ⟨j, hm⟩)).unop)
      exact Fin.ext hab
    · rw [dite_eq_right hm, dite_eq_right (fun h ↦ hm (fun he ↦ h (h₁.trans (he.trans h₂.symm))))]
  have hα : f.1.1.1 ≫ g.1.1.1 = k.1.1.1 ≫ l.1.1.1 := by
    apply Pointed.Hom.ext
    funext a
    cases a with
    | none => exact (f.1.1.1 ≫ g.1.1.1).map_point.trans (k.1.1.1 ≫ l.1.1.1).map_point.symm
    | some a =>
      let p := finSigmaFinEquiv.symm a.down
      let c : ULift.{u} (Fin (phiObjTens Y hY q').1.arity) :=
        ⟨finSigmaFinEquiv ⟨p.1, phiMapIdx Y hY θ p.1 p.2⟩⟩
      change g.1.1.1.toFun (some c) = l.1.1.1.toFun (k.1.1.1.toFun (some a))
      cases he : k.1.1.1.toFun (some a) with
      | none =>
        cases h' : g.1.1.1.toFun (some c) with
        | none => rfl
        | some d =>
          have ha := ((etaJRaw Y hY j q').choose_spec.2.2 c d).1 h'
          have hj := ha.1
          dsimp only [c] at hj
          rw [Equiv.symm_apply_apply] at hj
          obtain ⟨b, hb⟩ := (etaJRaw_mem Y hY j q a).2 hj
          cases he.symm.trans hb
      | some b =>
        let v := finSigmaFinEquiv.symm b.down
        let d : ULift.{u} (Fin (phiObjTens Z rfl (restrictQ Y hY j q')).1.arity) :=
          ⟨finSigmaFinEquiv ⟨v.1, phiMapIdx Z rfl θ' v.1 v.2⟩⟩
        apply ((etaJRaw Y hY j q').choose_spec.2.2 c d).2
        obtain ⟨hr, hab⟩ := ((etaJRaw Y hY j q).choose_spec.2.2 a b).1 he
        dsimp only [c, d]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact ⟨hr, hv _ _ _ _ hr hab⟩
  refine tensSquare f g k l hg (etaJRaw Y hY j q).choose_spec.1 hα ?_
  intro a b a' b' ha hb
  obtain ⟨_, ha₂⟩ := ((etaJRaw Y hY j q).choose_spec.2.2 _ _).1 ha
  obtain ⟨_, hb₂⟩ := ((etaJRaw Y hY j q).choose_spec.2.2 _ _).1 hb
  have hav (c d) (hc : k.1.1.1.toFun (some c) = some d) :
      g.1.1.1.toFun (f.1.1.1.toFun (some c)) = l.1.1.1.toFun (some d) := by
    exact (congrFun (congrArg Pointed.Hom.toFun hα) (some c)).trans
      (congrArg l.1.1.1.toFun hc)
  constructor
  · intro h
    exact ⟨(hav _ _ ha).symm.trans ((congrArg g.1.1.1.toFun h.1).trans (hav _ _ hb)),
      ha₂ ▸ hb₂ ▸ h.2⟩
  · intro h
    have hin : f.1.1.1.toFun (some a) = f.1.1.1.toFun (some b) := by
      obtain ⟨u, hu, hv'⟩ := l.2.1.1 _ _ h
      exact (hg u).unique ((hav _ _ ha).trans hu) ((hav _ _ hb).trans hv')
    exact ⟨hin, ha₂.symm ▸ hb₂.symm ▸ h.2⟩


/-- The natural transformation projecting a whole cone to its chosen block. -/
def rhoConeNatTrans (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) :
    relJoinFunctor (phiFunctor Y hY) ⟶
      relJoinFunctor (restrictQFunctor Y hY j ⋙ phiFunctor (tensCoordinate Y hY j) rfl) where
  app x := by
    cases x with
    | left q => exact etaJ Y hY j q
    | right _ => exact rhoTensSucc Y hY j
  naturality := by
    rintro (p | p) (q | q) f
    · exact etaJ_natural Y hY j f.down
    · exact (etaJ_comp_phiHom Y hY j p).symm
    · exact PEmpty.elim f
    · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The cone homotopy uses the nerve of the transformation of ordinary diagrams. -/
def rhoConeHomotopy (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity))
    {C : SSet.{u}} (F' : nerve (TensSuccCat Tens eObj eHom hid hcomp) ⟶ C) :
    SSet.Homotopy
      (relCostructuredCone (phiFunctor Y hY) ≫ F')
      (simplicialJoinBifunctor.map (nerveMap (restrictQFunctor Y hY j) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        relCostructuredCone (phiFunctor (tensCoordinate Y hY j) rfl) ≫ F') := by
  let T := MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ
  refine { h := relJoinPt T ▷ Δ[1] ≫ nerveNatTransCylinder (rhoConeNatTrans Y hY j) ≫ F'
           h₀ := ?_
           h₁ := ?_
           rel := by
             apply NatTrans.ext
             funext d
             apply ConcreteCategory.hom_ext
             rintro ⟨x, _⟩
             exact x.property.elim }
  · rw [SSet.ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_nerveNatTransCylinder, ← Category.assoc]
    rfl
  · rw [SSet.ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_nerveNatTransCylinder, ← Category.assoc,
      ← Category.assoc, map_relCostructuredCone]
    rfl

private theorem rhoConeHomotopy_eval (Y : TensSuccCat Tens eObj eHom hid hcomp)
    (hY : Y.fiber = ⟨1⟩) (j : ULift.{u} (Fin (eObj Y.obj).1.arity))
    {C : SSet.{u}} (F' : nerve (TensSuccCat Tens eObj eHom hid hcomp) ⟶ C)
    (x : (simplicialJoin (nerve (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ))
      (Δ[0] : SSet.{u})) _⦋0⦌) (w : Join (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) RelPt.{u})
    (hw : (relJoinPt _).app (op ⦋0⦌) x = nerveVertex w) :
    SSet.yonedaEquiv.symm (homEdge (rhoConeHomotopy Y hY j F') x).edge =
      nerveEdge ((rhoConeNatTrans Y hY j).app w) ≫ F' := by
  rw [homEdge_yoneda]
  change lift (SSet.const x) (𝟙 _) ≫ relJoinPt _ ▷ Δ[1] ≫
    nerveNatTransCylinder (rhoConeNatTrans Y hY j) ≫ F' = _
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp, hw,
    ← Category.assoc]
  refine congrArg (· ≫ F') (SSet.yonedaEquiv.injective ?_)
  exact (HigherToposTheory.WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder
    (rhoConeNatTrans Y hY j) (nerveVertex w)).trans (Equiv.apply_symm_apply _ _).symm

theorem rhoConeHomotopy_inl (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity))
    {C : SSet.{u}} (F' : nerve (TensSuccCat Tens eObj eHom hid hcomp) ⟶ C)
    (qx : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) :
    SSet.yonedaEquiv.symm
      (homEdge (rhoConeHomotopy Y hY j F')
        ((simplicialJoinInl _ (Δ[0] : SSet.{u})).app (op ⦋0⦌) (nerveVertex qx))).edge =
      nerveEdge (etaJ Y hY j qx) ≫ F' := by
  refine rhoConeHomotopy_eval Y hY j F' _ (Join.left qx) ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (inl_relJoinPt
    (T := MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ)) (op ⦋0⦌))
      (nerveVertex qx)).trans (ComposableArrows.ext₀ rfl)

theorem rhoConeHomotopy_apex (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity))
    {C : SSet.{u}} (F' : nerve (TensSuccCat Tens eObj eHom hid hcomp) ⟶ C) :
    SSet.yonedaEquiv.symm
      (homEdge (rhoConeHomotopy Y hY j F') (simplicialRightConeVertex _)).edge =
      nerveEdge (rhoTensSucc Y hY j) ≫ F' := by
  refine rhoConeHomotopy_eval Y hY j F' _ (Join.right relPt) ?_
  have he := congrArg SSet.yonedaEquiv
    (inr_relJoinPt (T := MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ))
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at he
  exact he

end
end HigherAlgebra.Monoidal.RelativeTensorFunctor
