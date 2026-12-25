module

public import UP0511.Imbalances

@[expose] public section

/-! # The integral cycle quotient in Section 5

Represent circulations by signed sums of legal polygons. Two such sums
are equivalent when their signed edge vectors differ by a sum of legal
four-sided perimeters. Equality of edge vectors is tested against all skew
integer labellings, including individual edge coordinates. Circulations.lean
proves that this presentation covers arbitrary integral circulations.
-/
namespace UP0511.Cycle
variable {V : Type} {G : Graph V}

def times (k : Int) (L : Chain V) : Chain V := L.map fun a => (a.1,k*a.2)

theorem eval_times (k : Int) (L : Chain V) (t : Row V) :
    evalChain t (times k L) = k * evalChain t L := by
  induction L with
  | nil => simp [times,evalChain]
  | cons a L ih =>
    obtain ⟨p,w⟩ := a
    unfold times at *
    rw [List.map_cons,evalChain,evalChain,ih,Int.mul_add,Int.mul_assoc]

structure Sum (G : Graph V) where
  raw : Chain V
  legal : LegalChain G raw

namespace Sum

def nil (G : Graph V) : Sum G := ⟨[],by simp [LegalChain]⟩
def one (p : Polygon V) (hp : p.Legal G) : Sum G :=
  ⟨[(p,1)],fun a ha => by obtain rfl := List.mem_singleton.mp ha; exact hp⟩
def plus (x y : Sum G) : Sum G := ⟨x.raw ++ y.raw,x.legal.append y.legal⟩
def mul (k : Int) (x : Sum G) : Sum G := ⟨times k x.raw,by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact x.legal b hb⟩
def val (x : Sum G) (d : V → V → Int) := integral x.raw d

@[simp] theorem val_nil (d : V → V → Int) : (nil G).val d = 0 := rfl
@[simp] theorem val_one (p : Polygon V) (hp : p.Legal G) (d : V → V → Int) :
    (one p hp).val d = p.imbalance d := by simp [one,val,integral,evalChain]
@[simp] theorem val_plus (x y : Sum G) (d : V → V → Int) :
    (x.plus y).val d = x.val d + y.val d := eval_append _ _ _
@[simp] theorem val_mul (k : Int) (x : Sum G) (d : V → V → Int) :
    (x.mul k).val d = k*x.val d := eval_times _ _ _

def Quad (x : Sum G) : Prop := ∀ a ∈ x.raw, a.1.vertices.length = 4
theorem nil_quad (G : Graph V) : (nil G).Quad := by simp [Quad,nil]
theorem Quad.plus {x y : Sum G} (h : x.Quad) (g : y.Quad) : (x.plus y).Quad :=
  fun a ha => (List.mem_append.mp ha).elim (h a) (g a)
theorem Quad.mul {x : Sum G} (h : x.Quad) (k : Int) : (x.mul k).Quad := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact h b hb

def Rel (x y : Sum G) : Prop :=
  ∃ q : Sum G, q.Quad ∧ ∀ d, Skew d → x.val d - y.val d = q.val d

theorem same {x y : Sum G} (h : ∀ d, Skew d → x.val d = y.val d) : Rel x y :=
  ⟨nil G,nil_quad G,fun d hd => by rw [h d hd,Int.sub_self,val_nil]⟩

instance eqv : Setoid (Sum G) where
  r := Rel
  iseqv := by
    constructor
    · exact fun _ => same (fun _ _ => rfl)
    · rintro x y ⟨q,hq,h⟩
      exact ⟨q.mul (-1),hq.mul _,fun d hd => by rw [val_mul,← h d hd]; omega⟩
    · rintro x y z ⟨q,hq,h⟩ ⟨r,hr,g⟩
      exact ⟨q.plus r,hq.plus hr,fun d hd => by rw [val_plus,← h d hd,← g d hd]; omega⟩

theorem plus_rel {x x' y y' : Sum G} (h : x ≈ x') (g : y ≈ y') :
    x.plus y ≈ x'.plus y' := by
  obtain ⟨q,hq,h⟩ := h
  obtain ⟨r,hr,g⟩ := g
  exact ⟨q.plus r,hq.plus hr,fun d hd => by
    rw [val_plus,val_plus,val_plus,← h d hd,← g d hd]; omega⟩

theorem mul_rel (k : Int) {x y : Sum G} (h : x ≈ y) : x.mul k ≈ y.mul k := by
  obtain ⟨q,hq,h⟩ := h
  exact ⟨q.mul k,hq.mul _,fun d hd => by rw [val_mul,val_mul,val_mul,← h d hd,Int.mul_sub]⟩

end Sum

abbrev A (G : Graph V) := Quotient (Sum.eqv (G := G))

def cls (x : Sum G) : A G := Quotient.mk _ x
def zero (G : Graph V) := cls (Sum.nil G)
def polygon (p : Polygon V) (hp : p.Legal G) := cls (Sum.one p hp)
def add (x y : A G) : A G :=
  Quotient.lift₂ (fun p q => cls (p.plus q))
    (fun _ _ _ _ h g => Quotient.sound (Sum.plus_rel h g)) x y
def scale (k : Int) (x : A G) : A G :=
  Quotient.lift (fun p => cls (p.mul k)) (fun _ _ h => Quotient.sound (Sum.mul_rel k h)) x
def sub (x y : A G) := add x (scale (-1) y)

theorem cls_eq {x y : Sum G} : cls x = cls y ↔ x.Rel y :=
  ⟨Quotient.exact,fun h => Quotient.sound (show x ≈ y from h)⟩

theorem add_comm (x y : A G) : add x y = add y x := by
  induction x, y using Quotient.inductionOn₂ with
  | _ p q => exact cls_eq.mpr (Sum.same (x := p.plus q) (y := q.plus p)
      fun d _ => by simp [Int.add_comm])

theorem add_assoc (x y z : A G) : add (add x y) z = add x (add y z) := by
  induction x, y, z using Quotient.inductionOn₃ with
  | _ p q r => exact cls_eq.mpr (Sum.same (x := (p.plus q).plus r) (y := p.plus (q.plus r))
      fun d _ => by simp [Int.add_assoc])

theorem add_zero (x : A G) : add x (zero G) = x := by
  induction x using Quotient.inductionOn with
  | _ p => exact cls_eq.mpr (Sum.same (x := p.plus (Sum.nil G)) (y := p) fun d _ => by simp)

theorem sub_self (x : A G) : sub x x = zero G := by
  induction x using Quotient.inductionOn with
  | _ p => exact cls_eq.mpr (Sum.same (x := p.plus (p.mul (-1))) (y := Sum.nil G)
      fun d _ => by simp; omega)

theorem scale_zero (x : A G) : scale 0 x = zero G := by
  induction x using Quotient.inductionOn with
  | _ p => exact cls_eq.mpr (Sum.same (x := p.mul 0) (y := Sum.nil G) fun d _ => by simp)

theorem scale_one (x : A G) : scale 1 x = x := by
  induction x using Quotient.inductionOn with
  | _ p => exact cls_eq.mpr (Sum.same (x := p.mul 1) (y := p) fun d _ => by simp)

theorem scale_add (k : Int) (x y : A G) :
    scale k (add x y) = add (scale k x) (scale k y) := by
  induction x, y using Quotient.inductionOn₂ with
  | _ p q => exact cls_eq.mpr (Sum.same (x := (p.plus q).mul k) (y := (p.mul k).plus (q.mul k))
      fun d _ => by simp [Int.mul_add])

theorem add_scale (k l : Int) (x : A G) :
    scale (k+l) x = add (scale k x) (scale l x) := by
  induction x using Quotient.inductionOn with
  | _ p => exact cls_eq.mpr (Sum.same (x := p.mul (k+l)) (y := (p.mul k).plus (p.mul l))
      fun d _ => by simp [Int.add_mul])

theorem scale_scale (k l : Int) (x : A G) : scale k (scale l x) = scale (k*l) x := by
  induction x using Quotient.inductionOn with
  | _ p => exact cls_eq.mpr (Sum.same (x := (p.mul l).mul k) (y := p.mul (k*l))
      fun d _ => by simp [Int.mul_assoc])

theorem quad_zero {q : Sum G} (h : q.Quad) : cls q = zero G :=
  cls_eq.mpr ⟨q,h,fun _ _ => Int.sub_zero _⟩

theorem balanced_zero [DecidableEq V] {x : Sum G} (h : Balanced x.raw) : cls x = zero G :=
  cls_eq.mpr (Sum.same (x := x) (y := Sum.nil G) fun _ hd => h.cancel _ hd)

structure Hom (G : Graph V) where
  f : A G → Int
  plus : ∀ x y, f (add x y) = f x + f y
  mul : ∀ k x, f (scale k x) = k * f x

theorem Hom.at_zero (f : Hom G) : f.f (zero G) = 0 := by
  have := f.mul 0 (zero G)
  rwa [scale_zero,Int.zero_mul] at this

theorem Hom.diff (f : Hom G) (x y : A G) : f.f (sub x y) = f.f x - f.f y := by
  rw [sub,f.plus,f.mul,Int.neg_mul,Int.one_mul,Int.sub_eq_add_neg]

end UP0511.Cycle
