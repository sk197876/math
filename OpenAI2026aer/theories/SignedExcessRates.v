(** OpenAI (2026), (3.1) and (3.2).
    The iterated exponential, its inverse on the required range, and
    the two growth comparisons for the signed-excess rate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section Rates.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_iterated_exp]: blueprint sx:new-rate. *)
Fixpoint aer_iterated_exp (j : nat) (x : R) : R :=
  if j is i.+1 then E (aer_iterated_exp i x) else x.

(** Source for [aer_iterated_log]: blueprint sx:new-rate.
    The inverse laws are used only on the stated domains. *)
Fixpoint aer_iterated_log (j : nat) (t : R) : R :=
  if j is i.+1 then aer_iterated_log i (L t) else t.

Local Notation X := aer_iterated_exp.

(** Source for [aer_iterated_exp_order]: blueprint sx:new-rate. *)
Lemma aer_iterated_exp_order j x y : (X j x <= X j y) = (x <= y).
Proof. by elim: j=> [|j IH] //=; rewrite real_exponential_order IH. Qed.

(** Source for [aer_iterated_exp_lower]: blueprint sx:new-rate. *)
Lemma aer_iterated_exp_lower j x : x <= X j x.
Proof.
elim: j=> [|j IH] //=.
have tangent := real_exponential_tangent laws (X j x).
lra.
Qed.

(** Source for [aer_iterated_log_exp]: blueprint sx:new-rate. *)
Lemma aer_iterated_log_exp j x : aer_iterated_log j (X j x) = x.
Proof. by elim: j=> [|j IH] //=; rewrite (real_logarithm_exponential laws) IH. Qed.

(** Source for [aer_iterated_exp_log]: blueprint sx:new-rate on the
    nonnegative-argument portion of the image of the iterated exponential. *)
Lemma aer_iterated_exp_log j t : X j 0 <= t -> X j (aer_iterated_log j t) = t.
Proof.
elim: j t=> [|j IH] t //= threshold.
have t0 := lt_le_trans (real_exponential_positive laws (X j 0)) threshold.
have log_threshold : X j 0 <= L t.
  by rewrite -real_exponential_order (real_exponential_logarithm laws).
by rewrite IH // (real_exponential_logarithm laws).
Qed.

(** Source for [aer_iterated_exp_increment]: blueprint sx:new-iterates(1). *)
Lemma aer_iterated_exp_increment j x y :
  0 <= x -> x <= y -> y - x <= X j y - X j x.
Proof.
move=> x0 xy; elim: j=> [|j IH] //=.
pose u := X j x.
pose v := X j y.
change (y - x <= E v - E u).
have u0 := le_trans x0 (aer_iterated_exp_lower j x).
have d0 : 0 <= v - u by rewrite subr_ge0 /u /v aer_iterated_exp_order.
have Eu1 : 1 <= E u by rewrite -(real_exponential_zero laws) real_exponential_order.
have E_v : E v = E u * E (v - u).
  by rewrite -(real_exponential_add laws) addrCA addrN addr0.
have tangent := real_exponential_tangent laws (v - u).
have inc : v - u <= E (v - u) - 1 by lra.
have first := ler_wpM2r d0 Eu1.
have second := ler_wpM2l (ltW (real_exponential_positive laws u)) inc.
rewrite mul1r in first.
have diff : E v - E u = E u * (E (v - u) - 1).
  by rewrite E_v mulrBr mulr1.
rewrite diff.
exact: le_trans IH (le_trans first second).
Qed.

(** Source for [aer_iterated_exp_root_gap]: blueprint sx:new-iterates(2),
    expressed by an eventual lower bound for each real level. *)
Lemma aer_iterated_exp_root_gap j A :
  exists b : R, 0 <= b /\ forall x, b <= x ->
    A <= X j x - X j (Num.sqrt x).
Proof.
pose m := Num.max 2 A.
have m2 : 2 <= m by rewrite le_max lexx.
have mA : A <= m by rewrite le_max lexx orbT.
have m0 : 0 <= m by lra.
exists (m^+2); split; first exact: sqr_ge0.
move=> x bound.
have x0 := le_trans (sqr_ge0 m) bound.
have root_lower := ler_wsqrtr bound.
rewrite sqrtr_sqr (ger0_norm m0) in root_lower.
have square := sqr_sqrtr x0.
have root_x : Num.sqrt x <= x.
  nra.
apply: le_trans (aer_iterated_exp_increment j (sqrtr_ge0 x) root_x).
nra.
Qed.

(** Source for [aer_iterated_exp_root_dominates]: blueprint
    sx:new-iterates(3), expressed by an eventual lower bound. *)
Lemma aer_iterated_exp_root_dominates j p :
  0 < p -> forall A, exists b : R, 0 <= b /\ forall x, b <= x ->
    A <= X j.+1 (Num.sqrt x) - p * X j x.
Proof.
elim: j p=> [|j IH] p p0 A.
- pose b := Num.max 1 (256 * (p + Num.max A 0)).
  have b1 : 1 <= b by rewrite le_max lexx.
  exists b; split; first by lra.
  move=> x b_x.
  have x1 := le_trans b1 b_x.
  have x0 : 0 <= x by lra.
  have size : 256 * (p + Num.max A 0) <= x.
    apply: le_trans b_x; by rewrite le_max lexx orbT.
  have A0 : 0 <= Num.max A 0 by rewrite le_max lexx orbT.
  have A_le : A <= Num.max A 0 by rewrite le_max lexx.
  have square := sqr_sqrtr x0.
  have fourth : (Num.sqrt x / 4)^+4 = x^+2 / 256.
    rewrite -[in RHS]square; field; by rewrite ?pnatr_eq0.
  have lower := @real_exponential_power_lower R 4 (Num.sqrt x) isT (sqrtr_ge0 x).
  rewrite fourth in lower.
  change (A <= E (Num.sqrt x) - p * x).
  have left : Num.max A 0 <= x / 256 - p by lra.
  nra.
have p1 : 0 < p + 1 by lra.
have [b [b0 gap]] := IH 1 ltr01 (L (p + 1)).
have before : b <= Num.max b A by rewrite le_max lexx.
have level : A <= Num.max b A by rewrite le_max lexx orbT.
exists (Num.max b A); split; first exact: le_trans b0 before.
move=> x bound.
have bx := le_trans before bound.
have Ax := le_trans level bound.
have x0 := le_trans b0 bx.
pose u := X j.+1 (Num.sqrt x).
pose v := X j x.
have separation : L (p + 1) <= u - v.
  by have := gap x bx; rewrite mul1r.
have exp_separation : p + 1 <= E (u - v).
  by rewrite -(real_exponential_logarithm laws p1) real_exponential_order.
have factor : E u - p * E v = E v * (E (u - v) - p).
  have integral := real_exponential_add laws v (u - v).
  rewrite addrCA addrN addr0 in integral.
  by rewrite {1}integral; ring.
change (A <= E u - p * E v).
have one_le : 1 <= E (u - v) - p by lra.
have scaled := ler_wpM2l (ltW (real_exponential_positive laws v)) one_le.
rewrite mulr1 in scaled.
rewrite factor; apply: le_trans scaled.
exact: le_trans Ax (aer_iterated_exp_lower j.+1 x).
Qed.

(** Source for [aer_signed_rate]: OpenAI (2026), (3.1).
    The domain is t >= exp_{2Q}(0). *)
Definition aer_signed_rate Q (t : R) :=
  X (Q * 2)%N (Num.sqrt (aer_iterated_log (Q * 2)%N t)).

(** Source for [aer_signed_rate_inverse]: blueprint ex:new-band-spacing,
    the inverse formula for the rate on its range. *)
Lemma aer_signed_rate_inverse Q t :
  X (Q * 2)%N 0 <= t ->
  X (Q * 2)%N ((aer_iterated_log (Q * 2)%N (aer_signed_rate Q t))^+2) = t.
Proof.
set j := (Q * 2)%N.
move=> t0.
have at_t := aer_iterated_exp_log t0.
have log_nonnegative : 0 <= aer_iterated_log j t.
  by rewrite -(aer_iterated_exp_order j) at_t.
by rewrite /aer_signed_rate -/j aer_iterated_log_exp sqr_sqrtr // at_t.
Qed.

(** Source for [aer_signed_rate_growth]: OpenAI (2026), (3.2).
    The threshold is chosen after Q, p and epsilon. *)
Theorem aer_signed_rate_growth Q p eps :
  (0 < Q)%N -> 0 < p -> 0 < eps ->
  exists t0, X (Q * 2)%N 0 <= t0 /\ forall t, t0 <= t ->
    real_power (L t) p <= eps * aer_signed_rate Q t /\
    aer_signed_rate Q t <= real_power t eps.
Proof.
case: Q=> [|Q]; first by [].
move=> _ p0 eps0.
pose j := (Q * 2)%N.
have depth : (Q.+1 * 2)%N = j.+2 by rewrite mulSn add2n.
have [b [b0 large]] := aer_iterated_exp_root_dominates j p0 (- L eps).
have [c [c0 small]] := aer_iterated_exp_root_gap j (- L eps).
pose a := Num.max b c.
have ba : b <= a by rewrite le_max lexx.
have ca : c <= a by rewrite le_max lexx orbT.
have a0 := le_trans b0 ba.
exists (X j.+2 a); split.
  by rewrite depth aer_iterated_exp_order.
move=> t a_t.
pose x := aer_iterated_log j.+2 t.
have threshold : X j.+2 0 <= t.
  apply: le_trans a_t.
  by rewrite aer_iterated_exp_order.
have tx : X j.+2 x = t := aer_iterated_exp_log threshold.
have ax : a <= x by rewrite -(aer_iterated_exp_order j.+2 a x) tx.
have t0 : 0 < t by rewrite -tx; exact: real_exponential_positive laws _.
have log_t : L t = E (X j x).
  by rewrite -tx /= (real_logarithm_exponential laws).
have log_t0 : 0 < L t by rewrite log_t; exact: real_exponential_positive laws _.
have rate_t : aer_signed_rate Q.+1 t = E (E (X j (Num.sqrt x))).
  by rewrite /aer_signed_rate depth.
split.
- have gap := large x (le_trans ba ax).
  have eps_rate : eps * aer_signed_rate Q.+1 t =
      E (L eps + E (X j (Num.sqrt x))).
    by rewrite rate_t (real_exponential_add laws) (real_exponential_logarithm laws).
  rewrite eps_rate (real_power_positive_base _ log_t0) log_t
    (real_logarithm_exponential laws) real_exponential_order.
  change (is_true (- L eps <= E (X j (Num.sqrt x)) - p * X j x)) in gap.
  lra.
have gap := small x (le_trans ca ax).
pose u := X j (Num.sqrt x).
pose v := X j x.
have exp_gap : E (u - v) <= eps.
  rewrite -(real_exponential_logarithm laws eps0) real_exponential_order.
  change (is_true (- L eps <= v - u)) in gap.
  lra.
have exp_ratio : E u = E (u - v) * E v.
  by rewrite -(real_exponential_add laws) subrK.
rewrite rate_t (real_power_positive_base _ t0) real_exponential_order log_t.
change (E u <= eps * E v).
by rewrite exp_ratio (ler_pM2r (real_exponential_positive laws v)).
Qed.
(** Source for [aer_signed_rate_monotone]: blueprint sx:new-growth(1). *)
Lemma aer_signed_rate_monotone Q s t :
  X (Q * 2)%N 0 <= s -> s <= t -> aer_signed_rate Q s <= aer_signed_rate Q t.
Proof.
set j := (Q * 2)%N.
move=> s0 st.
have t0 := le_trans s0 st.
have logs : aer_iterated_log j s <= aer_iterated_log j t.
  by rewrite -(aer_iterated_exp_order j) (aer_iterated_exp_log s0) (aer_iterated_exp_log t0).
rewrite /aer_signed_rate -/j aer_iterated_exp_order.
exact: ler_wsqrtr logs.
Qed.

(** Source for [aer_signed_rate_at_threshold]: blueprint sx:new-growth(1). *)
Lemma aer_signed_rate_at_threshold Q :
  aer_signed_rate Q (X (Q * 2)%N 0) = X (Q * 2)%N 0.
Proof. by rewrite /aer_signed_rate aer_iterated_log_exp sqrtr0. Qed.

(** Source for [aer_signed_rate_unbounded]: blueprint sx:new-growth(1),
    expressed by an eventual lower bound. *)
Lemma aer_signed_rate_unbounded Q b :
  exists t0, X (Q * 2)%N 0 <= t0 /\ forall t, t0 <= t -> b <= aer_signed_rate Q t.
Proof.
pose m := Num.max 0 b.
have m0 : 0 <= m by rewrite le_max lexx.
have bm : b <= m by rewrite le_max lexx orbT.
pose j := (Q * 2)%N.
pose t0 := X j (m^+2).
have t0_range : X j 0 <= t0 by rewrite /t0 aer_iterated_exp_order sqr_ge0.
exists t0; split=> // t t_large.
have bt0 : b <= aer_signed_rate Q t0.
  rewrite /aer_signed_rate -/j /t0 aer_iterated_log_exp sqrtr_sqr (ger0_norm m0).
  exact: le_trans bm (aer_iterated_exp_lower j m).
exact: le_trans bt0 (@aer_signed_rate_monotone Q t0 t t0_range t_large).
Qed.
End Rates.
