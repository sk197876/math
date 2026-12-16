(** OpenAI (2026), Proposition 8.3, blueprint in:bootstrap.
    Write s = -log r. The proof uses Z = T - log P only where P is
    positive. On a component with P at least K, compare (1 + 1/s) P
    with twice its initial value. The weight absorbs the integrable
    error in eq:in:moderatefrequency. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import Hom NormHigherCurveDerivativeUP RealCurveDerivativeUP
  RealCurveDerivativeLaws RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives
  PuncturedRealLinearLimits RealExponentialUP RealExponentialSealed RealExponentialLaws
  RealLogarithmDifferential FlatExponentialPowerBound.
From OpenAI2026aer Require Import InwardCalculus.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardBarrier.
Variable R : realType.
Local Notation D := (@has_real_curve_derivative R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_logarithmic_derivative]: blueprint in:bootstrap.
    The logarithm has derivative 1/x on the positive half-line. *)
Lemma aer_logarithmic_derivative (f : R -> R) (x v : R) :
  D f x v -> 0 < f x -> D (fun s => L (f s)) x (v/f x).
Proof.
move=> df positive.
have dlog := real_logarithm_differential positive.
have equal : real_logarithm_linear_term (f x) =
    @scalar_coefficient_linear_map R R^o (f x)^-1.
  apply: hom_ext=> h; exact: mulrC.
rewrite equal in dlog.
exact: (real_curve_derivative_compose df (real_curve_derivative_from_differential dlog)).
Qed.

(** Source for [aer_log_squared_bound]: blueprint in:bootstrap.
    The lower bound for Z at a moderate radius. *)
Lemma aer_log_squared_bound (u p : R) :
  256 <= u -> 0 < p -> p <= u^+2 -> L p <= u/2.
Proof.
move=> large p0 bound.
have u0 : 0 < u by lra.
rewrite -real_exponential_order (real_exponential_logarithm laws) //.
apply: le_trans bound _.
have step := @real_exponential_power_lower R 3 (u/2) (ltac:(by [])) (ltac:(by lra)).
apply: le_trans _ step.
have power := ler_wpM2r (sqr_ge0 u) large.
by rewrite !exprS !expr0 in power *; nra.
Qed.

(** Source for [aer_weighted_quotient_derivative]: blueprint in:bootstrap.
    A direct differentiation in the variable s. *)
Lemma aer_weighted_quotient_derivative (f : R -> R) (x d : R) :
  1 <= x -> D f x d ->
  D (fun s => (1+s^-1)*f s) x ((1+x^-1)*d - (x^-1)^+2 * f x).
Proof.
move=> x1 deriv.
have x0 := lt_le_trans ltr01 x1.
have plus : D (fun s => 1+s^-1) x (-((x^-1)^+2)).
  move=> e e0.
  have [r [r0 close]] := real_curve_reciprocal_actual_derivative (lt0r_neq0 x0) e0.
  exists r; split=> // h hh.
  have cancel : 1+(x+h)^-1-(1+x^-1) = (x+h)^-1-x^-1 by ring.
  by rewrite cancel; exact: close.
have product := real_curve_derivative_product plus deriv.
by rewrite mulNr addrC in product.
Qed.

Variables P T : R -> R.
Local Notation Z := (fun s => T s - L (P s)).

(** Source for [aer_arbitrarily_late_moderate]: blueprint in:bootstrap.
    If P > T squared on a final interval, then Z becomes positive
    there. The lower derivative bound then contradicts existence of
    the reciprocal on every finite interval. *)
Lemma aer_arbitrarily_late_moderate (a c : R) :
  0 < c ->
  (forall s, a <= s -> 1 <= T s) ->
  (forall s, a <= s -> (T s)^+2 < P s ->
     exists d, D Z s d /\ c * (T s)^+2 <= d) ->
  exists s, a <= s /\ P s <= (T s)^+2.
Proof.
move=> c0 positive growth; apply: contrapT=> none.
have high s : a <= s -> (T s)^+2 < P s.
  move=> as_; rewrite ltNge; apply/negP=> low; apply: none; by exists s.
have one s : a <= s -> 1 <= (T s)^+2.
  by move=> as_; have := positive _ as_; rewrite expr2; nra.
have step s : a <= s -> Z s - Z a >= c*(s-a).
  move=> as_; apply: (@aer_lower_slope R Z a s c as_).
  move=> t /andP[at_ _]; have [d [dz bound]] := growth t at_ (high _ at_).
  exists d; split=> //; apply: le_trans _ bound.
  by have := ler_wpM2l (ltW c0) (one t at_); rewrite mulr1.
pose b := a + (`|Z a| + 1)/c.
have pos : 0 < `|Z a| + 1 by have := normr_ge0 (Z a); lra.
have ab : a <= b by rewrite /b lerDl divr_ge0 ?ltW.
have eventually s : b <= s -> 0 < Z s.
  move=> bs.
  have lower := step s (le_trans ab bs).
  have bound : `|Z a|+1 <= c*(s-a).
    rewrite mulrC -ler_pdivrMr //.
    by move: bs; rewrite /b; lra.
  have opposite := ler_norm (- Z a); rewrite normrN in opposite; lra.
apply: (@aer_no_riccati_growth R Z b c c0 eventually).
move=> s bs; have as_ := le_trans ab bs.
have [d [dz bound]] := growth s as_ (high _ as_).
have ps := lt_trans (lt_le_trans ltr01 (one s as_)) (high s as_).
have log_pos : 0 <= L (P s).
  rewrite -(@real_logarithm_one R) real_logarithm_order //.
  exact: le_trans (one _ as_) (ltW (high _ as_)).
exists d; split=> //; apply: le_trans _ bound.
apply: (ler_wpM2l (ltW c0)).
have low := eventually s bs.
by rewrite !expr2; nra.
Qed.

(** Source for [aer_bound_on_component]: blueprint in:bootstrap.
    The growth of Z gives a lower bound for T throughout the component.
    The differential inequality is needed only below T to the fourth
    power. *)
Lemma aer_bound_on_component (a b : R) :
  1 <= a -> a <= b -> 256 <= T a -> P a <= (T a)^+2 ->
  (forall s, a <= s <= b -> 1 <= P s) ->
  (forall s, a <= s <= b -> exists d, D Z s d /\ 0 <= d) ->
  (forall s, a <= s <= b -> exists d, D P s d /\
    (P s <= (T s)^+4 -> d <= (s^-1)^+2 * P s / 4)) ->
  P b <= 2 * P a.
Proof.
move=> a1 ab large moderate one growing deriv.
have Pa := one a (andb_true_intro (conj (lexx _) ab)).
have Pa0 := lt_le_trans ltr01 Pa.
have log_small := aer_log_squared_bound large Pa0 moderate.
have lower s : a <= s <= b -> T a/2 <= T s.
  move=> /andP[as_ sb].
  have increase : 0*(s-a) <= Z s - Z a.
    apply: (@aer_lower_slope R Z a s 0 as_).
    move=> t /andP[at_ ts]; apply: growing; by rewrite at_ (le_trans ts sb).
  have ps := one s (andb_true_intro (conj as_ sb)).
  have log_pos : 0 <= L (P s).
    by rewrite -(@real_logarithm_one R) real_logarithm_order //; exact: lt_le_trans ltr01 ps.
  rewrite mul0r in increase; lra.
have active s : a <= s <= b -> 2*P a <= (T s)^+4.
  move=> range; have height := lower s range.
  have sq : (T a)^+2 <= 4*(T s)^+2 by rewrite !expr2; nra.
  have huge : 8 <= (T s)^+2 by rewrite expr2; nra.
  have mul := ler_wpM2r (sqr_ge0 (T s)) huge.
  by rewrite -exprD in mul; lra.
have small : (1+b^-1)*P b <= 2*P a.
  apply: (@aer_no_upward_crossing R (fun s => (1+s^-1)*P s) a b _ ab).
  - apply: (ler_wpM2r (ltW Pa0)).
    have : a^-1 <= 1 by rewrite invf_le1 //; exact: lt_le_trans ltr01 a1.
    by lra.
  move=> s range.
  have s1 := le_trans a1 (andP range).1.
  have s0 := lt_le_trans ltr01 s1.
  have Ps0 := lt_le_trans ltr01 (one s range).
  have si : 0 < s^-1 <= 1 by rewrite invr_gt0 s0 invf_le1.
  have [d [dp bound]] := deriv s range.
  exists ((1+s^-1)*d - (s^-1)^+2*P s); split.
  - exact: aer_weighted_quotient_derivative s1 dp.
  move=> level.
  have bigger : P s <= (1+s^-1)*P s.
    by rewrite mulrDl mul1r lerDl mulr_ge0 ?invr_ge0 ?ltW.
  rewrite level in bigger.
  have step := bound (le_trans bigger (active s range)).
  have factor : 0 <= 1+s^-1 by have := (andP si).1; lra.
  have upper := ler_wpM2l factor step.
  have pos : 0 < (s^-1)^+2*P s by rewrite mulr_gt0 // exprn_gt0 // invr_gt0.
  have := (andP si).2; nra.
apply: le_trans _ small.
have ps := one b (andb_true_intro (conj ab (lexx _))).
have b0 := lt_le_trans ltr01 (le_trans a1 ab).
by rewrite mulrDl mul1r lerDl mulr_ge0 ?invr_ge0; lra.
Qed.
(** Source for [aer_frequency_upper]: blueprint in:bootstrap.
    At the last contact with K the component starts again at K.
    The initial component may start at the larger value P a. *)
Theorem aer_frequency_upper (a K : R) :
  1 <= a -> 1 <= K ->
  (forall s, a <= s -> 256 <= T s /\ K <= (T s)^+2) ->
  P a <= (T a)^+2 ->
  (forall s, a <= s -> K <= P s -> exists d, D Z s d /\ 0 <= d) ->
  (forall s, a <= s -> exists d, D P s d /\
    (K <= P s -> P s <= (T s)^+4 -> d <= (s^-1)^+2 * P s / 4)) ->
  forall s, a <= s -> P s <= 2 * Num.max K (P a).
Proof.
move=> a1 k1 size first growth deriv b ab.
have Kmax : K <= Num.max K (P a) by rewrite le_max lexx.
have Pmax : P a <= Num.max K (P a) by rewrite le_max lexx orbT.
case: (leP (P b) K)=> ends; first by lra.
have begin : exists t, a <= t <= b /\ P t <= Num.max K (P a) /\
    P t <= (T t)^+2 /\ forall s, t <= s <= b -> K <= P s.
  case: (pselect (exists x, a <= x <= b /\ P x <= K))=> [[x [/andP[ax xb] low]]|none].
  - have diff s : x <= s <= b -> exists d, D P s d.
      by move=> /andP[xs _]; have [d [dp _]] := deriv s (le_trans ax xs); exists d.
    have [t [/andP[xt tb] [level later]]] := aer_last_contact xb low ends diff.
    have at_ := le_trans ax xt.
    exists t; split; first by rewrite at_ (ltW tb).
    rewrite level; split=> //; split; first exact: (size t at_).2.
    move=> s /andP[ts sb]; case: (eqVneq t s)=> [<-|ne]; first by rewrite level.
    by apply: ltW; apply: later; rewrite lt_neqAle ne ts sb.
  exists a; split; first by rewrite lexx ab.
  split=> //; split=> // s range.
  rewrite leNgt; apply/negP=> smaller; apply: none; exists s; by split=> //; exact: ltW.
have [t [/andP[at_ tb] [start [moderate high]]]] := begin.
have two : 0 <= (2:R) by rewrite ler0n.
apply: le_trans _ (ler_wpM2l two start).
apply: (aer_bound_on_component (le_trans a1 at_) tb (size t at_).1 moderate).
- by move=> s hs; exact: (le_trans k1 (high s hs)).
- move=> s hs; exact: (growth s (le_trans at_ (andP hs).1) (high s hs)).
move=> s hs; have [d [dp step]] := deriv s (le_trans at_ (andP hs).1).
by exists d; split=> //; exact: (step (high s hs)).
Qed.

(** Source for [aer_frequency_lower]: blueprint in:bootstrap.
    Once P falls below -K it stays there. The signed mass A then
    decreases in inward time, in contradiction to its limit zero. *)
Theorem aer_frequency_lower (A : R -> R) (a K : R) :
  (forall s, a <= s -> exists d, D P s d /\ (P s <= -K -> d < 0)) ->
  (forall s, a <= s -> P s <= -K -> A s < 0 /\ exists d, D A s d /\ d <= 0) ->
  (forall t u, a <= t -> u < 0 -> exists b, t <= b /\ u < A b) ->
  forall t, a <= t -> -K < P t.
Proof.
move=> derivative negative zero t at_; rewrite ltNge; apply/negP=> low.
have later b : t <= b -> P b <= -K.
  move=> tb; apply: (aer_no_upward_crossing tb low)=> s /andP[ts _].
  have [d [dp sign]] := derivative s (le_trans at_ ts).
  by exists d; split=> // same; apply: sign; rewrite same.
have [b [tb larger]] := zero t _ at_ (negative t at_ low).1.
have step : A b - A t <= 0*(b-t).
  apply: (@aer_upper_slope R A t b 0 tb)=> x /andP[tx _].
  exact: (negative x (le_trans at_ tx) (later _ tx)).2.
by rewrite mul0r in step; lra.
Qed.
End InwardBarrier.
