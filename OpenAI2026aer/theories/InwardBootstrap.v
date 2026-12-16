(** OpenAI (2026), Proposition 8.3, blueprint in:bootstrap.
    From the two collar bounds with multiplier one and the three
    frequency inequalities we deduce a uniform bound for A/H.
    The variable s is -log r. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives PuncturedRealLinearLimits
  ScalarAbsoluteValueCurve RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import InwardCalculus InwardBarrier FrequencyBounds
  InwardErrors InwardPointwise.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardBootstrap.
Variable R : realType.
Local Notation D := (@has_real_curve_derivative R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_inward_log]: blueprint in:new-variables,
    eq:in:variables. Write log(r squared / H) in the parameter s. *)
Definition aer_inward_log (H : R -> R) (s : R) := -2*s - L (H s).

(** Source for [aer_inward_logE]: blueprint in:new-variables,
    eq:in:variables. *)
Lemma aer_inward_logE (H : R -> R) (s : R) :
  0 < H s -> aer_inward_log H s = L ((E (-s))^+2 / H s).
Proof.
move=> pos; have ep := real_exponential_positive laws (-s).
rewrite real_logarithm_ratio ?exprn_gt0 // expr2 real_logarithm_product //
  (real_logarithm_exponential laws) /aer_inward_log; ring.
Qed.

Variables m C c a : R.
Variables A H N w v h eta : R -> R.
Local Notation T := (aer_inward_log H).
Local Notation P := (fun s => A s/H s).
Local Notation Z := (fun s => T s - L (P s)).
Local Notation K := (aer_frequency_threshold m C).

(** Source for [aer_inward_estimates]: blueprint in:new-variables,
    eq:in:exponentialerror, in:collar and in:frequency. The functions
    v and h are the outward logarithmic derivatives of A and H divided
    by H. The square of w is the normalised radial energy. *)
Record aer_inward_estimates : Prop := {
  aer_inward_dimension : 0 <= m;
  aer_inward_constant : 1 <= C;
  aer_inward_power : 0 < c;
  aer_inward_height : forall s, a <= s -> 0 < H s;
  aer_inward_mass : forall s, a <= s -> `|A s| <= C * (E (-s))^+2;
  aer_inward_log_lower : forall s, a <= s -> 2*s-C <= T s;
  aer_inward_error_size : forall s, a <= s -> 0 <= eta s <= C * E (-(c*T s));
  aer_inward_height_derivative : forall s, a <= s -> D H s (-(h s)*H s);
  aer_inward_mass_derivative : forall s, a <= s -> D A s (-(v s)*H s);
  aer_inward_frequency : forall s, a <= s ->
    aer_frequency_estimates m C (E (-s)) ((T s)^+20)^-1 (eta s)
      (P s) (N s) (w s) (v s) (h s)
}.

Hypothesis inward : aer_inward_estimates.

(** Source for [aer_inward_mass_limit]: blueprint in:bootstrap.
    The factor r squared in A suffices to exclude a negative limit. *)
Lemma aer_inward_mass_limit (t u : R) :
  a <= t -> u < 0 -> exists b, t <= b /\ u < A b.
Proof.
move=> at_ u0.
have C0 := lt_le_trans ltr01 (aer_inward_constant inward).
have pos : 0 < -u/C by rewrite divr_gt0 // oppr_gt0.
pose b := Num.max t (1 - L (-u/C)/2).
have tb : t <= b by rewrite /b le_max lexx.
have lower : 1-L (-u/C)/2 <= b by rewrite /b le_max lexx orbT.
have small : C * (E (-b))^+2 < -u.
  rewrite mulrC -ltr_pdivlMr // expr2 -(real_exponential_add laws).
  rewrite -[ltRHS](real_exponential_logarithm laws pos)
    (real_exponential_strict_order laws); lra.
have mass := le_lt_trans (aer_inward_mass inward (le_trans at_ tb)) small.
exists b; split=> //; move: mass; rewrite ltr_norml=> /andP[lo _]; lra.
Qed.

(** Source for [aer_inward_quotient_derivative]: blueprint in:bootstrap.
    The change from log r to s reverses both derivatives. *)
Lemma aer_inward_quotient_derivative (s : R) :
  a <= s -> D P s (P s*h s-v s).
Proof.
move=> as_.
have nz := lt0r_neq0 (aer_inward_height inward as_).
have inverse := real_curve_derivative_compose (aer_inward_height_derivative inward as_)
  (real_curve_reciprocal_actual_derivative nz).
have product := real_curve_derivative_product (aer_inward_mass_derivative inward as_) inverse.
have equal : -v s*H s*(H s)^-1 + A s*(-h s*H s*(-((H s)^-1)^+2)) =
    P s*h s-v s by field.
by rewrite equal in product.
Qed.

(** Source for [aer_inward_log_height_derivative]: blueprint in:bootstrap.
    The inward derivative of log H is -h. *)
Lemma aer_inward_log_height_derivative (s : R) :
  a <= s -> D (fun u => L (H u)) s (-h s).
Proof.
move=> as_; have pos := aer_inward_height inward as_.
have log := aer_logarithmic_derivative (aer_inward_height_derivative inward as_) pos.
by rewrite mulfK ?gt_eqF in log.
Qed.

(** Source for [aer_inward_Z_derivative]: blueprint in:bootstrap.
    Differentiate Z only at parameters where P is positive. *)
Lemma aer_inward_Z_derivative (s : R) :
  a <= s -> 0 < P s -> D Z s (v s/P s-2).
Proof.
move=> as_ pos.
have dt := has_real_curve_derivative_subtract (scalar_slope_actual_derivative (-2) s)
  (aer_inward_log_height_derivative as_).
have dl := aer_logarithmic_derivative (aer_inward_quotient_derivative as_) pos.
have equal (p : R) : 0 < p -> -2 - -h s - (p*h s-v s)/p = v s/p-2.
  by move=> p0; field; rewrite gt_eqF.
rewrite -(equal _ pos).
exact: has_real_curve_derivative_subtract dt dl.
Qed.
(** Source for [aer_inward_tail]: blueprint in:bootstrap,
    eq:in:exponentialerror. A single initial time suffices for all
    estimates in the three frequency ranges. *)
Lemma aer_inward_tail (B : R) :
  0 <= B -> exists b, a <= b /\ 1 <= b /\ forall s, b <= s ->
  [ /\ 256 <= T s, K <= (T s)^+2,
    aer_scale_errors C s (T s) (eta s) & eta s*(1+B) <= 1/8 ].
Proof.
move=> B0.
have [t [t1 tail]] := aer_late_scale_errors
  (aer_inward_constant inward) (aer_inward_power inward) B0.
pose b := Num.max a (Num.max t (Num.max C (Num.max 256 K))).
exists b; split; first by rewrite /b le_max lexx.
split; first by rewrite /b !le_max (le_trans t1 (lexx t)) orbT.
move=> s; rewrite /b !ge_max=> /andP[as_ /andP[ts /andP[Cs /andP[large high]]]].
have bound := aer_inward_log_lower inward as_.
have st : s <= T s by lra.
have big := le_trans large st.
have tpos : 1 <= T s by lra.
have [errors size] := tail _ _ _ ts st (aer_inward_error_size inward as_).
split=> //; apply: le_trans (le_trans high st) _.
by rewrite expr2; nra.
Qed.

(** Source for [aer_bounded_inward_frequency]: blueprint in:bootstrap,
    first assertion of Proposition 8.3. Apply the lower comparison on
    the whole final interval and the upper comparison from a moderate
    point of that interval. *)
Theorem aer_bounded_inward_frequency :
  exists b B, a <= b /\ 1 <= B /\ forall s, b <= s -> `|P s| <= B.
Proof.
have m0 := aer_inward_dimension inward.
have C1 := aer_inward_constant inward.
have K1 := (aer_frequency_threshold_large m0 C1).1.
have [b [ab [b1 tail]]] := aer_inward_tail (lexx 0).
have data s (bs : b <= s) := aer_inward_frequency inward (le_trans ab bs).
have size s (bs : b <= s) : 256 <= T s /\ K <= (T s)^+2.
  by have [large threshold _ _] := tail s bs.
have neg s (bs : b <= s) : P s <= -K -> v s > 0 /\ P s*h s-v s < 0.
  have [_ high errors _] := tail s bs.
  exact: (aer_negative_frequency_derivative m0 C1 errors (data s bs) high).
have low : forall s, b <= s -> -K < P s.
  apply: (@aer_frequency_lower R P A b K).
  - move=> s bs; exists (P s*h s-v s); split.
    + exact: (aer_inward_quotient_derivative (le_trans ab bs)).
    by move=> below; exact: (neg s bs below).2.
  - move=> s bs below.
    have as_ := le_trans ab bs.
    have pos := aer_inward_height inward as_.
    split.
    + have smaller : P s < 0 by lra.
      by move: smaller; rewrite ltr_pdivrMr // mul0r.
    exists (-v s*H s); split; first exact: (aer_inward_mass_derivative inward as_).
    by rewrite mulNr oppr_le0 mulr_ge0 ?ltW //; exact: (neg s bs below).1.
  move=> t u bt; exact: (aer_inward_mass_limit (le_trans ab bt)).
pose d := (256*C^+2)^-1.
have d0 : 0 < d by rewrite /d invr_gt0 mulr_gt0 // exprn_gt0 //; exact: lt_le_trans ltr01 C1.
have pos s (bs : b <= s) (high : K <= P s) :
    D Z s (v s/P s-2) /\ 0 <= v s/P s-2 /\
    ((T s)^+2 <= P s -> d*(T s)^+2 <= v s/P s-2).
  have [_ k errors _] := tail s bs.
  split; last exact: (aer_positive_frequency_derivative m0 C1 errors (data s bs) k high).
  exact: (aer_inward_Z_derivative (le_trans ab bs) (lt_le_trans ltr01 (le_trans K1 high))).
have start : exists t, b <= t /\ P t <= (T t)^+2.
  apply: (@aer_arbitrarily_late_moderate R P T b d d0).
  - by move=> s bs; have := (size s bs).1; lra.
  move=> s bs above.
  have high := le_trans (size s bs).2 (ltW above).
  have [dz [_ step]] := pos s bs high.
  by exists (v s/P s-2); split=> //; exact: (step (ltW above)).
have [t [bt moderate]] := start.
have upper : forall s, t <= s -> P s <= 2 * Num.max K (P t).
  apply: (@aer_frequency_upper R P T t K (le_trans b1 bt) K1 _ moderate).
  - move=> s ts; exact: (size s (le_trans bt ts)).
  - move=> s ts high; have [dz [inc _]] := pos s (le_trans bt ts) high.
    by exists (v s/P s-2).
  move=> s ts; have bs := le_trans bt ts.
  have [_ _ errors _] := tail s bs.
  exists (P s*h s-v s); split.
  - exact: (aer_inward_quotient_derivative (le_trans ab bs)).
  move=> high; exact: (aer_moderate_inward_derivative m0 C1 errors (data s bs) (le_trans K1 high)).
have km : K <= Num.max K (P t) by rewrite le_max lexx.
exists t, (2 * Num.max K (P t)); split; first exact: le_trans ab bt.
split; first by lra.
move=> s ts; rewrite ler_norml (upper s ts) andbT.
by have := low s (le_trans bt ts); lra.
Qed.
End InwardBootstrap.
