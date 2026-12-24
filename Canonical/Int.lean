module

namespace Canonical

public section

namespace Int

/-! `Int` is encoded with `zero`, `succ`, and `pred` in place of its constructors and recursor. -/

abbrev zero : Int := 0
@[expose] def succ (z : Int) : Int := z + 1
@[expose] def pred (z : Int) : Int := z - 1

theorem succ_pred (z : Int) : succ (pred z) = z := Int.sub_add_cancel z 1
theorem pred_succ (z : Int) : pred (succ z) = z := Int.add_sub_cancel z 1
theorem cancel (z : Int) : succ (pred z) = z ∧ pred (succ z) = z := ⟨succ_pred z, pred_succ z⟩

@[expose] def ind {motive : Int → Sort _} (h0 : motive zero) (hs : ∀ z, motive z → motive (succ z))
  (hp : ∀ z, motive z → motive (pred z)) : ∀ z, motive z
| Int.ofNat n => n.rec h0 fun x => hs (Int.ofNat x)
| Int.negSucc n => n.rec (hp 0 h0) fun x => hp (Int.negSucc x)

variable {motive : Int → Prop} (h0 : motive zero) (hs : ∀ z, motive z → motive (succ z))
  (hp : ∀ z, motive z → motive (pred z))

theorem ind_zero : ind h0 hs hp zero = h0 := rfl
theorem ind_succ (z : Int) : ind h0 hs hp (succ z) = hs z (ind h0 hs hp z) := rfl
theorem ind_pred (z : Int) : ind h0 hs hp (pred z) = hp z (ind h0 hs hp z) := rfl

theorem ofNat_zero : Int.ofNat .zero = zero := rfl
theorem ofNat_succ (n : Nat) : Int.ofNat n.succ = succ (Int.ofNat n) := rfl
theorem negSucc_zero : Int.negSucc .zero = pred zero := rfl
theorem negSucc_succ (n : Nat) : Int.negSucc n.succ = pred (Int.negSucc n) := rfl

theorem lit (n : Nat) : (OfNat.ofNat (n + 1) : Int) = succ (OfNat.ofNat n) := rfl

theorem add_succ (a b : Int) : a + succ b = succ (a + b) := (Int.add_assoc a b 1).symm
theorem add_pred (a b : Int) : a + pred b = pred (a + b) := (Int.add_sub_assoc a b 1).symm
theorem succ_add (a b : Int) : succ a + b = succ (a + b) := Int.add_right_comm a 1 b
theorem pred_add (a b : Int) : pred a + b = pred (a + b) := Int.add_right_comm a (-1) b

theorem neg_succ (a : Int) : -succ a = pred (-a) := Int.neg_add
theorem neg_pred (a : Int) : -pred a = succ (-a) := Int.neg_add.trans (congrArg (-a + ·) (Int.neg_neg 1))

theorem mul_succ (a b : Int) : a * succ b = a * b + a := (Int.mul_add a b 1).trans (congrArg (a * b + ·) (Int.mul_one a))
theorem mul_pred (a b : Int) : a * pred b = a * b + -a := (Int.mul_add a b (-1)).trans (congrArg (a * b + ·) (Int.mul_neg_one a))
theorem succ_mul (a b : Int) : succ a * b = a * b + b := (Int.add_mul a 1 b).trans (congrArg (a * b + ·) (Int.one_mul b))
theorem pred_mul (a b : Int) : pred a * b = a * b + -b := (Int.add_mul a (-1) b).trans (congrArg (a * b + ·) (Int.neg_one_mul b))

abbrev le.step {a b : Int} (h : a ≤ b) : a ≤ succ b := Int.le_add_one h

theorem le.rec {a : Int} {motive : ∀ b, a ≤ b → Prop} (refl : motive a (Int.le_refl a))
    (step : ∀ b (h : a ≤ b), motive b h → motive (succ b) (le.step h)) : ∀ b (h : a ≤ b), motive b h :=
  fun b h => match b, Int.le.dest h with
    | _, ⟨n, rfl⟩ =>
      (Nat.rec (motive := fun n => Σ' h, motive (a + n) h)
        ((Int.add_zero a).symm ▸ ⟨Int.le_refl a, refl⟩)
        (fun n ⟨h, ih⟩ => (Int.add_assoc a n 1) ▸ ⟨le.step h, step _ h ih⟩) n).2

theorem le.rec_refl {a : Int} {motive : ∀ b, a ≤ b → Prop} (refl : motive a (Int.le_refl a))
    (step : ∀ b (h : a ≤ b), motive b h → motive (succ b) (le.step h)) :
    le.rec refl step a (Int.le_refl a) = refl := rfl

theorem le.rec_step {a : Int} {motive : ∀ b, a ≤ b → Prop} (refl : motive a (Int.le_refl a))
    (step : ∀ b (h : a ≤ b), motive b h → motive (succ b) (le.step h)) (b : Int) (h : a ≤ b) :
    le.rec refl step (succ b) (le.step h) = step b h (le.rec refl step b h) := rfl

theorem lt_def (a b : Int) : (a < b) = (succ a ≤ b) := rfl

end Int
