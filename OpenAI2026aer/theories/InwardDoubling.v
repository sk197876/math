(** OpenAI (2026), Proposition 8.3, blueprint in:bootstrap.
    Height comparison on every interval of fixed logarithmic length
    and selection of a radius with both energies bounded. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives PuncturedRealLinearLimits
  ScalarAbsoluteValueCurve RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import InwardCalculus InwardBarrier FrequencyBounds
  InwardErrors InwardPointwise InwardBootstrap.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardDoubling.
Variable R : realType.
Local Notation D := (@has_real_curve_derivative R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Variables m C c a : R.
Variables A H N w v h eta : R -> R.
Local Notation P := (fun s => A s/H s).
Local Notation dP := (fun s => P s*h s-v s).
Hypothesis inward : aer_inward_estimates m C c a A H N w v h eta.

(** Source for [aer_inward_energy_bound]: blueprint in:bootstrap,
    eq:in:integralenergy. First fix B and then reduce the radius
    again so that the error times (1+B) is at most 1/8. *)
Theorem aer_inward_energy_bound :
  exists b B, a <= b /\ 1 <= B /\ forall s, b <= s ->
  [ /\ `|P s| <= B, dP s <= aer_energy_constant m B - (w s)^+2/2,
       h s <= 12 + (w s)^+2 & N s <= 2*w s+1 ].
Proof.
have [t [B [at_ [B1 bound]]]] := aer_bounded_inward_frequency inward.
have [u [_ [_ tail]]] := aer_inward_tail inward (le_trans ler01 B1).
exists (Num.max t u), B; split; first by rewrite le_max at_.
split=> // s; rewrite ge_max=> /andP[ts us].
have [_ _ errors small] := tail s us.
have data := aer_scaled_frequency_bounds (aer_inward_dimension inward)
  (aer_inward_constant inward) errors (aer_inward_frequency inward (le_trans at_ ts)).
split; first exact: (bound s ts).
- exact: (aer_integral_energy_derivative data (bound s ts) small).
- exact: (aer_bounded_height_derivative data).
exact: (aer_energy_from_radial data).
Qed.

Variables b B : R.
Hypotheses (ab : a <= b) (B1 : 1 <= B)
  (bounds : forall s, b <= s ->
  [ /\ `|P s| <= B, dP s <= aer_energy_constant m B - (w s)^+2/2,
       h s <= 12 + (w s)^+2 & N s <= 2*w s+1 ]).
Local Notation F := (aer_energy_constant m B).

(** Source for [aer_inward_log_comparison]: blueprint in:bootstrap,
    eq:in:doubling. The radial term cancels in the derivative of
    twice P minus log H. The bound for the other sign of log H is
    the lower height derivative estimate. *)
Lemma aer_inward_log_comparison (s t : R) :
  b <= s -> s <= t ->
  -(12+2*F)*(t-s) - 4*B <= L (H t)-L (H s) <= m*(t-s).
Proof.
move=> bs st.
have lower : (2*P t-L (H t)) - (2*P s-L (H s)) <= (12+2*F)*(t-s).
  apply: (@aer_upper_slope R (fun x => 2*P x-L (H x)) s t (12+2*F) st).
  move=> x /andP[sx _]; have bx := le_trans bs sx; have ax := le_trans ab bx.
  have [_ energy height _] := bounds bx.
  exists (2*dP x - -h x); split; last by lra.
  exact: (has_real_curve_derivative_subtract
    (real_curve_derivative_scale 2 (aer_inward_quotient_derivative inward ax))
    (aer_inward_log_height_derivative inward ax)).
apply/andP; split.
- have [pt _ _ _] := bounds (le_trans bs st).
  have [ps _ _ _] := bounds bs.
  move: pt ps; rewrite !ler_norml=> /andP[pt _] /andP[_ ps]; lra.
apply: (@aer_upper_slope R (fun x => L (H x)) s t m st).
move=> x /andP[sx _]; have ax := le_trans ab (le_trans bs sx).
exists (-h x); split; first exact: (aer_inward_log_height_derivative inward ax).
by have := aer_height_frequency_lower (aer_inward_frequency inward ax); lra.
Qed.

(** Source for [aer_inward_height_comparison]: blueprint in:bootstrap,
    eq:in:doubling. The estimates hold for arbitrary nonnegative
    logarithmic length d. *)
Lemma aer_inward_height_comparison (s d : R) :
  b <= s -> 0 <= d ->
  E (-(12+2*F)*d-4*B)*H s <= H (s+d) <= E (m*d)*H s.
Proof.
move=> bs d0; have st : s <= s+d by rewrite lerDl.
have as_ := le_trans ab bs.
have hs := aer_inward_height inward as_.
have ht := aer_inward_height inward (le_trans as_ st).
have hlog := aer_inward_log_comparison bs st.
rewrite (addrAC s d (-s)) subrr add0r in hlog.
move: hlog=> /andP[lower upper].
apply/andP; split.
- rewrite -ler_pdivlMr // -real_logarithm_order ?divr_gt0 ?(real_exponential_positive laws) //.
  by rewrite (real_logarithm_exponential laws) real_logarithm_ratio.
rewrite -ler_pdivrMr // -real_logarithm_order ?divr_gt0 ?(real_exponential_positive laws) //.
by rewrite (real_logarithm_exponential laws) real_logarithm_ratio.
Qed.

(** Source for [aer_select_inward_time]: blueprint in:bootstrap,
    last assertion of Proposition 8.3. If the radial energy exceeded
    the bound on a unit interval, the decrease of P would exceed 2B. *)
Lemma aer_select_inward_time (s : R) :
  b <= s -> exists t, s <= t <= s+1 /\
  (w t)^+2 <= 2*(F+2*B+1) /\ N t <= 2*(F+2*B+1)+2.
Proof.
move=> bs.
have st : s <= s+1 by rewrite lerDl.
have pick : exists t, s <= t <= s+1 /\ (w t)^+2 <= 2*(F+2*B+1).
  apply: contrapT=> none.
  have decrease : P (s+1)-P s <= -(2*B+1)*(s+1-s).
    apply: (@aer_upper_slope R P s (s+1) _ st)=> t ht.
    have bt := le_trans bs (andP ht).1.
    have [_ deriv _ _] := bounds bt.
    exists (dP t); split; first exact: (aer_inward_quotient_derivative inward (le_trans ab bt)).
    have high : 2*(F+2*B+1) < (w t)^+2.
      by rewrite ltNge; apply/negP=> small; apply: none; exists t.
    lra.
  have [pt _ _ _] := bounds (le_trans bs st).
  have [ps _ _ _] := bounds bs.
  rewrite (addrAC s 1 (-s)) subrr add0r mulr1 in decrease.
  move: pt ps; rewrite !ler_norml=> /andP[pt _] /andP[_ ps]; lra.
have [t [ht radial]] := pick.
have [_ _ _ normal] := bounds (le_trans bs (andP ht).1).
exists t; split=> //; split=> //.
by have := sqr_ge0 (w t-1); rewrite !expr2 in radial *; nra.
Qed.
End InwardDoubling.
