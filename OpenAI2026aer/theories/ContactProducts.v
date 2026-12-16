(** OpenAI (2026), Lemma 4.1. Two finite product estimates
    for the heat equation and for the spatial oscillation of
    the kernel. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground TopologicalProductMaps
  RealCurveDerivativeUP RealCurveDerivativeLaws RealDerivativeContinuity
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives
  ScalarAbsoluteValueCurve FlatPolynomialPositiveDifferential
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound.
From OpenAI2026aer Require Import ContactPotential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Products.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_contact_omit]: blueprint ct:new-periodised.
    Replace the factor of index i by one. *)
Definition aer_contact_omit n (f : 'I_n -> R) (i : 'I_n) :=
  \prod_j if j == i then 1 else f j.
Local Notation omit := aer_contact_omit.

(** Source for [aer_contact_omit_product]: blueprint ct:new-periodised.
    Separate one coordinate in the product. *)
Lemma aer_contact_omit_product n (f : 'I_n -> R) i :
    \prod_j f j = f i * omit f i.
Proof.
rewrite (bigD1 i) // /omit /= big_mkcond.
congr (_ * _); apply: eq_bigr=> j _; by case: (j == i).
Qed.

Local Lemma first n (f : 'I_n.+1 -> R) :
    omit f ord0 = \prod_(i < n) f (lift ord0 i).
Proof.
rewrite /omit big_ord_recl eqxx mul1r.
by apply: eq_bigr=> i _; rewrite /= ?lift_eqF.
Qed.

Local Lemma rest n (f : 'I_n.+1 -> R) (i : 'I_n) :
    omit f (lift ord0 i) = f ord0 * omit (fun j => f (lift ord0 j)) i.
Proof.
rewrite /omit big_ord_recl /= ?eq_liftF.
congr (_ * _); apply: eq_bigr=> j _.
Qed.

(** Source for [aer_contact_product_derivative]: blueprint ct:new-periodised.
    The usual product rule, with no division by a factor. *)
Theorem aer_contact_product_derivative n (f : 'I_n -> R -> R)
    (x : R) (d : 'I_n -> R) :
    (forall i, D (f i) x (d i)) ->
    D (fun t => \prod_i f i t) x
      (\sum_i d i * omit (fun j => f j x) i).
Proof.
elim: n f d=> [|n ih] f d df.
- have eq : (fun t => \prod_i f i t) = (fun _ : R => 1).
    by apply: funext=> t; rewrite big_ord0.
  by rewrite eq big_ord0; exact: aer_contact_constant_derivative.
pose g (i : 'I_n) := f (lift ord0 i).
pose h (i : 'I_n) := d (lift ord0 i).
have tail := ih g h (fun i => df (lift ord0 i)).
have eq : (fun t => \prod_i f i t) =
    (fun t => f ord0 t * \prod_i g i t).
  by apply: funext=> t; rewrite big_ord_recl.
rewrite eq big_ord_recl first.
have sum : \sum_(i < n) d (lift ord0 i) * omit (fun j => f j x) (lift ord0 i) =
    f ord0 x * \sum_i h i * omit (fun j => g j x) i.
  rewrite mulr_sumr; apply: eq_bigr=> i _.
  by rewrite rest mulrCA.
rewrite sum; exact (real_curve_derivative_product (df ord0) tail).
Qed.

(** Source for [aer_contact_product_bound]: blueprint ct:new-periodised.
    A bound for the product from a common bound for its
    factors. *)
Lemma aer_contact_product_bound n (B : R) (f : 'I_n -> R) :
    (forall i, `|f i| <= B) -> `|\prod_i f i| <= B^+n.
Proof.
elim: n f=> [|n ih] f hf; first by rewrite big_ord0 normr1 expr0.
rewrite big_ord_recl normrM exprS.
exact (ler_pM (normr_ge0 _) (normr_ge0 _) (hf ord0)
  (ih _ (fun i => hf (lift ord0 i)))).
Qed.

(** Source for [aer_contact_product_coefficient]: blueprint ct:new-periodised.
    The bound satisfies the recurrence from adding one
    factor to the product. *)
Fixpoint aer_contact_product_coefficient n (B : R) :=
  if n is k.+1 then B^+k + B * aer_contact_product_coefficient k B else 0.

(** Source for [aer_contact_product_difference]: blueprint ct:new-periodised.
    Change one factor at a time. *)
Theorem aer_contact_product_difference n (B e : R) (f g : 'I_n -> R) :
    0 <= B -> 0 <= e ->
    (forall i, `|f i| <= B) -> (forall i, `|g i| <= B) ->
    (forall i, `|f i - g i| <= e) ->
    `|\prod_i f i - \prod_i g i| <= aer_contact_product_coefficient n B * e.
Proof.
move=> bp ep.
elim: n f g=> [|n ih] f g hf hg diff.
- by rewrite !big_ord0 subrr normr0 /= mul0r.
pose u (i : 'I_n) := f (lift ord0 i).
pose v (i : 'I_n) := g (lift ord0 i).
have hu := fun i : 'I_n => hf (lift ord0 i).
have hv := fun i : 'I_n => hg (lift ord0 i).
have bd := @aer_contact_product_bound n B u hu.
have near := ih u v hu hv (fun i => diff (lift ord0 i)).
rewrite !big_ord_recl.
have eq (x y a b : R) : x*a-y*b = (x-y)*a + y*(a-b) by ring.
rewrite eq /= [(B^+n + B * _) * e]mulrDl [B^+n * e]mulrC -[B * _ * e]mulrA.
apply: le_trans (ler_normD _ _) _.
rewrite !normrM.
exact (lerD (ler_pM (normr_ge0 _) (normr_ge0 _) (diff ord0) bd)
  (ler_pM (normr_ge0 _) (normr_ge0 _) (hg ord0) near)).
Qed.
End Products.
