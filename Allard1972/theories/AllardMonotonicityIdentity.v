(** Allard (1972), 5.1 and 5.1(1), pp. 443–445, for a varifold over
    R^n whose first variation is a Radon measure on R^n, at an
    arbitrary centre a. Allard's proof assumes a = 0; the centred
    varifold of [AllardRadialTranslation] carries the weight, the
    total variation, the polar field of 4.3(2) and the integrals of
    the formula to those of V. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerProductUP Hom TensorUP MetricClosedBalls RealMetricBackground LebesgueScalarMeasure
  MeasureUP MeasureBasic MeasurePushforward MeasureSupportUP MeasureSupport MeasureSubsetIntegral
  RadonMeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence MeasurableFunctionUP
  PartialFunctionUP SummableRealFunctionUP HomeomorphismUP RealExponentialSealed.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardRadialCumulativeMeasures AllardRadialVariationCumulative AllardRadialStieltjesIdentity
  AllardRadialKappa AllardRadialMonotonicity AllardRadialTranslation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardMonotonicityIdentity.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation cb := (@metric_closed_ball R X).
Local Notation idE := (hom_of_linear (linear_id E)).
Local Notation inner := (@euclidean_inner_product R n).

(** Source for [allard_5_1_kappa]: Allard 5.1, p. 443:
    kappa(V,a,t)(x) = (t ||V|| B(a,t))^(-1) (x - a) for x in B(a,t) and
    kappa(V,a,t)(x) = 0 otherwise. The field depends on V only through
    the measure mu = ||V||. Definition. *)
Definition allard_5_1_kappa (mu : set X -> \bar R) (a : X) (t : R) (x : X) : E :=
  if mdist a x <= t then (t * fine (mu (cb a t)))^-1 *: (x - a : E) else 0.

(** Source for [allard_5_1_annulus]: Allard 5.1(1), p. 443: the integrand
    |x - a|^(-k-2) |S_perp(x - a)|^2 E(|x - a|) on {(x,S) : r < |x - a| <= s},
    and 0 elsewhere, with E = exp o u. Definition. *)
Definition allard_5_1_annulus (a : X) (r s : R) (u : R -> R) (z : GB) : R :=
  if (r < mdist a z.1) && (mdist a z.1 <= s)
  then ((mdist a z.1)^+k.+2)^-1 * exp (u (mdist a z.1)) *
    N ((idE - (set_val z.2 : Hom E E)) (z.1 - a : E))^+2
  else 0.

Lemma allard_shift_distance (a x : X) : mdist (0 : X) (allard_point_shift a x) = mdist a x.
Proof.
by rewrite !inner_metric_distanceE /allard_point_shift sub0r opprB.
Qed.

Lemma allard_shift_ball (a : X) (t : R) :
  allard_point_shift a @^-1` cb 0 t = cb a t.
Proof.
apply/seteqP; split=> x; rewrite /preimage /metric_closed_ball /=;
  by rewrite allard_shift_distance.
Qed.

Lemma allard_centred_ball_weight (V : set GB -> \bar R) (a : X) (t : R) :
  varifold_weight (allard_centred_varifold a V) (cb 0 t) = varifold_weight V (cb a t).
Proof.
by rewrite allard_centred_varifold_weight /measure_pushforward allard_shift_ball.
Qed.

Lemma allard_centred_kappa (V : set GB -> \bar R) (a : X) (t : R) (x : X) :
  allard_radial_kappa (allard_centred_varifold a V) t (allard_point_shift a x) =
  allard_5_1_kappa (varifold_weight V) a t x.
Proof.
by rewrite /allard_radial_kappa /allard_5_1_kappa allard_shift_distance
  allard_centred_ball_weight.
Qed.

Lemma allard_centred_varifold_cancel (V : set GB -> \bar R) (a : X) :
  allard_centred_varifold (- a) (allard_centred_varifold a V) = V.
Proof.
apply: funext=> B; rewrite /allard_centred_varifold /measure_pushforward; congr V.
apply/seteqP; split=> [[x S]|[x S]];
  by rewrite /preimage /allard_bundle_shift /allard_point_shift /= opprK subrK.
Qed.

Lemma allard_centred_support (V : set GB -> \bar R) (a x : X) :
  measure_support (varifold_weight V) x ->
  measure_support (varifold_weight (allard_centred_varifold a V)) (allard_point_shift a x).
Proof.
move=> support_x.
have law := measure_support_neighborhood_law (measure_support_specification
  (varifold_weight (allard_centred_varifold a V))).
apply/law=> G open_G G_x.
rewrite allard_centred_varifold_weight /measure_pushforward.
have [continuous_shift _ _ _] := allard_point_shift_homeomorphism a.
apply: (measure_support_neighborhood_law (measure_support_specification (varifold_weight V)) x).1
  support_x _ _ G_x.
by move/continuousP: continuous_shift; apply.
Qed.

Section Centre.
Variables (V : set GB -> \bar R) (a : X) (r s : R).
Local Notation variation := (total_first_variation V).
Local Notation mu t := (fine (varifold_weight V (cb a t))).
Local Notation W := (allard_centred_varifold a V).

(** Source for [allard_5_1_1_euclidean]: Allard 5.1(1), pp. 443–445, for
    V in V_k(R^n) with ||delta V|| a Radon measure on R^n: if
    dist(a, spt ||V||) < r < s, then with
    E(rho) = exp int_r^rho delta V(kappa(V,a,t)) dL^1 t,
    s^(-k) ||V|| B(a,s) E(s) - r^(-k) ||V|| B(a,r)
      = int_{r < |x-a| <= s} |x-a|^(-k-2) |S_perp(x-a)|^2 E(|x-a|) dV(x,S).
    Here delta V(kappa(V,a,t)) = rate(t) is given by 4.3(2), with the
    polar field eta of 4.3(1)–(2), and u(t) = int_r^t rate dL^1. The
    hypothesis dist(a, spt ||V||) < r is written with a point of the
    support. Direct formalisation. *)
Theorem allard_5_1_1_euclidean :
  is_varifold V -> is_radon_measure variation -> 0 < r -> r < s ->
  (exists x : X, measure_support (varifold_weight V) x /\ mdist a x < r) ->
  exists (eta : E -> E) (rate u : R -> R) (c : R),
    [ /\ [ /\ forall x, N (eta x) <= 1,
        (forall v, is_measure_measurable_function variation
          (real_total_integrand (fun x : X => inner v (eta x)))) &
        allard_radial_polar_representation V eta],
      (forall t, r <= t <= s -> is_measure_integral variation
        (real_total_integrand (fun x : X =>
          inner (allard_5_1_kappa (varifold_weight V) a t x) (eta x))) (rate t)%:E),
      (forall t, r <= t <= s ->
        is_measure_subset_integral lambda `[r,t] (real_total_integrand rate) (u t)%:E),
      is_measure_integral V (real_total_integrand (allard_5_1_annulus a r s u)) c%:E &
      (s^+k)^-1 * mu s * exp (u s) - (r^+k)^-1 * mu r = c ].
Proof.
move=> is_V radon_variation r0 rs [x [support_x x_r]].
have is_W := allard_centred_varifold_is_varifold a is_V.
have radon_W := allard_centred_total_variation_radon a is_V radon_variation.
have support_W : exists y : X,
    measure_support (varifold_weight W) y /\ mdist (0 : X) y < r.
  exists (allard_point_shift a x); split; first exact: allard_centred_support.
  by rewrite allard_shift_distance.
have [eta [u [c [[bound_eta meas_eta represents] kappa_integrals integrals annulus_W balance]]]] :=
  allard_radial_monotonicity_at_origin is_W radon_W r0 rs support_W.
have [bound_V meas_V represents_V] := allard_centred_polar_representation (- a) is_W
  bound_eta meas_eta represents.
rewrite allard_centred_varifold_cancel in meas_V represents_V.
pose rate t := allard_radial_variation_cumulative eta (total_first_variation W) t /
  (t * fine (varifold_weight W (cb 0 t))).
exists (fun y => eta (y + - a)), rate, u, c; split.
- by split; [exact: bound_V | exact: meas_V | exact: represents_V].
- move=> t inside.
  have h := (allard_centred_total_variation_integral a _ _ is_V).1 (kappa_integrals t inside).
  apply: (measure_integral_graph_equivalent _ h)=> y v.
  by rewrite !real_total_integrand_graph allard_centred_kappa.
- exact: integrals.
- have h := (allard_centred_varifold_integral a _ _ is_V).1 annulus_W.
  apply: (measure_integral_graph_equivalent _ h)=> z v.
  rewrite !real_total_integrand_graph /allard_5_1_annulus.
  have radius_z : @allard_bundle_radius R n k (allard_bundle_shift a z) = mdist a z.1.
    by rewrite -allard_shift_distance inner_metric_distanceE sub0r inner_normN.
  by rewrite radius_z.
- by rewrite -balance !allard_centred_ball_weight.
Qed.

(** Source for [allard_5_1_monotone_step_euclidean]: proof of Allard
    5.1(3), p. 446, and of blueprint new:mono, for V in V_k(R^n) with
    ||delta V|| a Radon measure on R^n: if 0 < r < s, ||V|| B(a,r) > 0,
    0 <= Lambda and ||delta V|| B(a,t) <= Lambda ||V|| B(a,t) for
    r <= t <= s, then
    r^(-k) ||V|| B(a,r) exp(Lambda r) <= s^(-k) ||V|| B(a,s) exp(Lambda s).
    Proof step. *)
Theorem allard_5_1_monotone_step_euclidean (Lambda : R) :
  is_varifold V -> is_radon_measure variation -> 0 < r -> r < s -> 0 < mu r ->
  0 <= Lambda ->
  (forall t, r <= t <= s ->
    (variation (cb a t) <= Lambda%:E * varifold_weight V (cb a t))%E) ->
  (r^+k)^-1 * mu r * exp (Lambda * r) <= (s^+k)^-1 * mu s * exp (Lambda * s).
Proof.
move=> is_V radon_variation r0 rs mass_r Lambda0 bound.
have is_W := allard_centred_varifold_is_varifold a is_V.
have radon_W := allard_centred_total_variation_radon a is_V radon_variation.
have variationE t : total_first_variation W (cb 0 t) = variation (cb a t).
  by rewrite (allard_centred_total_variation a is_V) /measure_pushforward allard_shift_ball.
have step := allard_radial_monotone_step_at_origin is_W radon_W r0 rs _ Lambda0.
rewrite !allard_centred_ball_weight in step.
apply: step=> // t inside.
by rewrite variationE allard_centred_ball_weight; exact: bound.
Qed.

End Centre.

End AllardMonotonicityIdentity.
