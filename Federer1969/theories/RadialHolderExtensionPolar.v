(** Federer (1969), 5.2.12, p. 550: the square-norm estimate for the
    reflected annulus. Federer applies the area formula of 3.2.3 to phi on
    {x : rho < |x| < 3 rho/2}, with J_m phi(x) = (2 rho |x|^-1 - 1)^(m-1)
    >= 3^(1-m). Here the same inequality
      int |omega o phi|^2 over the annulus <= 3^(m-1) |omega|_{0,rho}^2
    is derived from the polar formula of 3.2.13: on the sphere of radius r
    the map phi is the dilation by 2 rho - r, r^(m-1) <= 3^(m-1)
    (2 rho - r)^(m-1) for r <= 3 rho/2, and the reflection r |-> 2 rho - r
    preserves L^1. The result gives
      int g1 <= int g2 + 3^(m-1) int g2
    for the squared norms g1 of the extension and g2 of the data. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealMetricBackground EuclideanLebesgueDimensions
  LebesgueScalarMeasure HausdorffMeasure MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasurePushforward MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralUniqueness MeasureIntegralComparison
  MeasureNonnegativeLowerIntegral MeasureIntegralGraphEquivalence
  MeasureSubsetIntegral MeasureIntegralAddition MeasureIntegralScaleLaw
  MeasureUpperIntegralScale InjectivePushforwardIntegral
  ScalarIntervalIsometryIntegral PartialFunctionUP PartialFunctionBasic
  PartialFunctionPostcomposition PartialFunctionPrecomposition
  PartialZeroExtension PartialDensityProduct PartialExtendedArithmetic
  PartialExtendedOrderLoci ExtendedRealPartial SummableRealFunctionUP
  ExtendedRealOrderTopology SphereConstantIntegral PolarUnitSphereIntegral
  PolarUnitSphereFormula.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [total_integral_nonnegative]: Federer 2.4.2, p. 81,
    the integral of a nonnegative function is nonnegative; used for the
    square norms in 5.2.12, p. 550. *)
Lemma total_integral_nonnegative (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (g : X -> R) a :
  is_measure mu -> (forall x, 0 <= g x) ->
  is_measure_integral mu (real_total_integrand g) a -> (0 <= a)%E.
Proof.
move=> hm hg ha.
have he := measure_lower_integral_unique
  (measure_lower_integral_specification _ _) ha.2.2.
rewrite -he; apply: measure_lower_integral_nonnegative=> //.
apply: (measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm)).
move=> x _; exists (g x)%:E; split; first by apply/real_total_integrand_graph.
by rewrite lee_fin.
Qed.

Section RadialPolarComparison.
Variable R : realType.
Variable m : nat.
Hypothesis hm0 : (0 < m)%N.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation T := (inner_metric_space ip).
Local Notation H := (@hausdorff_measure R T (m-1)).
Local Notation hH := (@hausdorff_measure_is_measure R T (m-1)).
Local Notation S := ([set x : X | N x = 1]).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hL := (lebesgue_scalar_is_measure R).
Local Notation radial := ([set r : R | 0 < r]).

(** Source for [radial_polar_integrand]: Federer 3.2.13, p. 250, the
    function r |-> r^(m-1) int_S g(r u) dH^(m-1) u on the positive radii,
    extended by 0 to R, as used for 5.2.12, p. 550. *)
Definition radial_polar_integrand (g : X -> R) :=
  partial_function_zero_extension (0 : extended_real_line R) radial
    (weighted_unit_sphere_integral (real_total_integrand g)).

(** Source for [radial_polar_integrand_positive]: Federer 3.2.13,
    p. 250, the value at a positive radius. *)
Lemma radial_polar_integrand_positive (g : X -> R) (r F : R) :
  0 < r ->
  is_measure_subset_integral H S (real_total_integrand (fun u => g (r *: u)))
    F%:E ->
  partial_function_graph (radial_polar_integrand g) r (F * r ^+ (m-1))%:E.
Proof.
move=> hr hF.
rewrite /radial_polar_integrand partial_function_zero_extension_on //.
apply/partial_density_product_graph.
exists F%:E, (r ^+ (m-1))%:E; split; last by split.
apply/unit_sphere_dilation_integral_graph.
apply: (measure_integral_graph_equivalent _ hF)=> u y.
rewrite !partial_function_zero_extension_graph.
split=> [[[hu hy]|hOff]|[[hu hy]|hOff]]; try by right.
- left; split=> //; exact: hy.
- left; split=> //; exact: hy.
Qed.

(** Source for [radial_polar_integrand_nonpositive]: Federer 3.2.13,
    p. 250, the value 0 off the positive radii. *)
Lemma radial_polar_integrand_nonpositive (g : X -> R) (r : R) :
  r <= 0 -> partial_function_graph (radial_polar_integrand g) r 0%E.
Proof.
move=> hr.
rewrite /radial_polar_integrand partial_function_zero_extension_off //.
by rewrite /= ltNge hr.
Qed.

(** Source for [sphere_integral_monotone]: Federer 2.4.3(4), p. 82,
    on the unit sphere with H^(m-1), as used in 3.2.13, p. 250. *)
Lemma sphere_integral_monotone (f g : X -> R) (a b : R) :
  (forall u, S u -> f u <= g u) ->
  is_measure_subset_integral H S (real_total_integrand f) a%:E ->
  is_measure_subset_integral H S (real_total_integrand g) b%:E -> a <= b.
Proof.
move=> hfg ha hb.
have hLe := measure_integral_monotone hH ha hb.
rewrite -lee_fin; apply: hLe.
apply: (measure_almost_everywhere_mono hH _
  (measure_almost_everywhere_true hH)).
move=> u _; case: (pselect (S u))=> hu.
- exists (f u)%:E, (g u)%:E; split.
    by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
  split; last by rewrite lee_fin; exact: hfg.
  by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
- exists 0%E, 0%E; split; first by rewrite partial_function_zero_extension_off.
  by split; rewrite ?partial_function_zero_extension_off.
Qed.

(** Source for [sphere_integral_zero]: Federer 2.4.2, p. 81, the
    integral of 0 on the unit sphere, as in 3.2.13, p. 250. *)
Lemma sphere_integral_zero (f : X -> R) :
  (forall u, S u -> f u = 0) ->
  is_measure_subset_integral H S (real_total_integrand f) 0%E.
Proof.
move=> hf.
have h := @sphere_constant_subset_integral R m (m-1) 1 0 f (lexx 0) hf.
by rewrite mul0e in h.
Qed.

(** Source for [sphere_integral_nonnegative]: Federer 2.4.2, p. 81. *)
Lemma sphere_integral_nonnegative (f : X -> R) (a : R) :
  (forall u, S u -> 0 <= f u) ->
  is_measure_subset_integral H S (real_total_integrand f) a%:E -> 0 <= a.
Proof.
move=> hf ha.
exact: (sphere_integral_monotone hf
  (sphere_integral_zero (fun _ _ => erefl)) ha).
Qed.

Variable rho : R.
Hypothesis hrho : (0 : R) < rho.
Variables g w : X -> R.
Hypothesis hg0 : forall x, 0 <= g x.
Hypothesis hw0 : forall x, 0 <= w x.
Hypothesis hgS : forall s : R, exists F : R,
  is_measure_subset_integral H S (real_total_integrand (fun u => g (s *: u)))
    F%:E.
Hypothesis hwS : forall s : R, exists F : R,
  is_measure_subset_integral H S (real_total_integrand (fun u => w (s *: u)))
    F%:E.
Hypothesis hInner : forall (r : R) u, S u -> 0 < r -> r < rho ->
  g (r *: u) <= w (r *: u).
Hypothesis hAnnulus : forall (r : R) u, S u -> rho < r -> r < 3 * rho / 2 ->
  g (r *: u) <= w ((2 * rho - r) *: u).
Hypothesis hOuter : forall (r : R) u, S u -> 3 * rho / 2 <= r ->
  g (r *: u) = 0.

(** Source for [radial_ball_data]: Federer 5.2.12, p. 550, the squared
    norm of omega on U(0,rho), extended by 0. *)
Definition radial_ball_data (y : X) : R := if N y < rho then w y else 0.

Let hNorm (s : R) u : 0 < s -> S u -> N (s *: u) = s.
Proof.
move=> hs hu; rewrite inner_normZ (gtr0_norm hs).
by rewrite (hu : N u = 1) mulr1.
Qed.

(** Source for [radial_ball_data_value]: Federer 5.2.12, p. 550, the
    values of the weighted sphere integrals of the data. *)
Lemma radial_ball_data_value (s : R) :
  exists v : R, 0 <= v /\
    partial_function_graph (radial_polar_integrand radial_ball_data) s v%:E /\
    (0 < s -> s < rho -> forall F : R, is_measure_subset_integral H S
      (real_total_integrand (fun u => w (s *: u))) F%:E -> v = F * s ^+ (m-1)).
Proof.
have hr := hrho.
have [hs|hs] := leP s 0.
  exists 0; split=> //; split; first exact: radial_polar_integrand_nonpositive.
  by [].
have hsm : 0 <= s ^+ (m-1) by rewrite exprn_ge0 // ltW.
have [hsr|hsr] := ltP s rho.
  have [F hF] := hwS s.
  have hF' : is_measure_subset_integral H S
      (real_total_integrand (fun u => radial_ball_data (s *: u))) F%:E.
    apply: (measure_integral_graph_equivalent _ hF)=> u y.
    rewrite !partial_function_zero_extension_graph !real_total_integrand_graph.
    split=> [[[hu hy]|hOff]|[[hu hy]|hOff]]; try by right.
    - left; split=> //; by rewrite /radial_ball_data hNorm // hsr.
    - left; split=> //; by move: hy; rewrite /radial_ball_data hNorm // hsr.
  have hF0 : 0 <= F.
    apply: (sphere_integral_nonnegative _ hF)=> u _; exact: hw0.
  exists (F * s ^+ (m-1)); split; first exact: mulr_ge0.
  split; first exact: radial_polar_integrand_positive.
  move=> _ _ F' hF''.
  by case: (measure_integral_unique hF hF'')=> ->.
have hZ : is_measure_subset_integral H S
    (real_total_integrand (fun u => radial_ball_data (s *: u))) 0%:E.
  apply: sphere_integral_zero=> u hu.
  by rewrite /radial_ball_data hNorm // ltNge hsr.
exists 0; split=> //; split.
  by have := radial_polar_integrand_positive hs hZ; rewrite mul0r.
by [].
Qed.

Local Notation c := ((3 : R) ^+ (m-1)).

(** Source for [radial_reflected_majorant]: Federer 5.2.12, p. 550, the
    majorant G(r) + 3^(m-1) G(2 rho - r) of the radial integrand of the
    squared norm of the extension, with G the radial integrand of the
    data. *)
Definition radial_reflected_majorant :=
  partial_extended_function_add (radial_polar_integrand radial_ball_data)
    (partial_extended_function_scale c
      (partial_function_precompose (fun t : R => 2 * rho - t)
        (radial_polar_integrand radial_ball_data))).

(** Source for [radial_reflected_majorant_value]: Federer 5.2.12,
    p. 550. *)
Lemma radial_reflected_majorant_value (r v1 v2 : R) :
  partial_function_graph (radial_polar_integrand radial_ball_data) r v1%:E ->
  partial_function_graph (radial_polar_integrand radial_ball_data)
    (2 * rho - r) v2%:E ->
  partial_function_graph radial_reflected_majorant r (v1 + c * v2)%:E.
Proof.
move=> h1 h2; apply/partial_extended_function_add_graph.
exists v1%:E, (c * v2)%:E; split=> //; split; first by exists v2%:E.
by rewrite /extended_add /= EFinD.
Qed.

(** Source for [radial_reflected_majorant_le]: Federer 5.2.12, p. 550,
    the comparison of the radial integrands, for every radius r != rho. *)
Lemma radial_reflected_majorant_le (r : R) : r != rho ->
  partial_extended_le_locus (radial_polar_integrand g)
    radial_reflected_majorant r.
Proof.
move=> hrr; have hr := hrho.
have hc : 0 <= c by rewrite exprn_ge0 // ler0n.
have [v1 [hv1 [hG1 hE1]]] := radial_ball_data_value r.
have [v2 [hv2 [hG2 hE2]]] := radial_ball_data_value (2 * rho - r).
have hQ := radial_reflected_majorant_value hG1 hG2.
have hsum : 0 <= v1 + c * v2 by rewrite addr_ge0 // mulr_ge0.
have [hr0|hr0] := leP r 0.
  exists 0%E, (v1 + c * v2)%:E; split.
    exact: radial_polar_integrand_nonpositive.
  by split=> //; rewrite lee_fin.
have [F1 hF1] := hgS r.
have hP1 := radial_polar_integrand_positive hr0 hF1.
have hrm : 0 <= r ^+ (m-1) by rewrite exprn_ge0 // ltW.
exists (F1 * r ^+ (m-1))%:E, (v1 + c * v2)%:E; split=> //; split=> //.
rewrite lee_fin.
have [hr1|hr1] := ltP r rho.
  have [F hF] := hwS r.
  have hle := sphere_integral_monotone (fun u hu => hInner hu hr0 hr1) hF1 hF.
  rewrite (hE1 hr0 hr1 F hF).
  have := ler_wpM2r hrm hle; have := mulr_ge0 hc hv2; lra.
have hr1' : rho < r by rewrite lt_neqAle eq_sym hrr hr1.
have [hr2|hr2] := ltP r (3 * rho / 2).
  have hs0 : 0 < 2 * rho - r by lra.
  have hs1 : 2 * rho - r < rho by lra.
  have [F hF] := hwS (2 * rho - r).
  have hle := sphere_integral_monotone
    (fun u hu => hAnnulus hu hr1' hr2) hF1 hF.
  rewrite (hE2 hs0 hs1 F hF).
  have hF0 : 0 <= F.
    apply: (sphere_integral_nonnegative _ hF)=> u _; exact: hw0.
  have hpow : r ^+ (m-1) <= c * (2 * rho - r) ^+ (m-1).
    rewrite -exprMn; apply: lerXn2r; rewrite ?nnegrE; lra.
  have h1 := ler_wpM2r hrm hle.
  have h2 := ler_wpM2l hF0 hpow.
  have e : F * (c * (2 * rho - r) ^+ (m-1)) =
      c * (F * (2 * rho - r) ^+ (m-1)).
    by rewrite mulrCA.
  lra.
have hle0 (u : X) : S u -> g (r *: u) <= (fun _ : X => 0) u.
  by move=> hu; rewrite (hOuter hu hr2).
have hle := sphere_integral_monotone hle0 hF1
  (sphere_integral_zero (fun _ _ => erefl)).
have := ler_wpM2r hrm hle; rewrite mul0r; lra.
Qed.

(** Source for [radial_reflected_integral_bound]: Federer 5.2.12,
    p. 550, int g1 <= int g2 + 3^(m-1) int g2 for the squared norm g1
    of the extension and the squared norm g2 of the data on U(0,rho). *)
Theorem radial_reflected_integral_bound a1 a2 :
  is_measure_integral mu (real_total_integrand g) a1 ->
  is_measure_integral mu (real_total_integrand radial_ball_data) a2 ->
  (a1 <= a2 + c%:E * a2)%E.
Proof.
move=> h1 h2; have hr := hrho.
have [b1 [hb1 hP1]] :=
  polar_unit_sphere_integral_formula hm0 (ex_intro _ a1 h1).
have [b2 [hb2 hP2]] :=
  polar_unit_sphere_integral_formula hm0 (ex_intro _ a2 h2).
rewrite -(measure_integral_unique hb1 h1) -(measure_integral_unique hb2 h2).
have hb20 : (0 <= b2)%E.
  apply: (total_integral_nonnegative (euclidean_lebesgue_is_measure R m) _ hb2).
  by move=> y; rewrite /radial_ball_data; case: ifP=> // _; exact: hw0.
pose u := fun t : real_line_metric R => 2 * rho - t.
have hInj : injective u.
  by move=> s t h; exact: oppr_inj (addrI _ h).
have hPush : measure_pushforward u L = L :=
  scalar_reflection_shift_pushforward (2 * rho).
have hRefl : is_measure_integral L
    (partial_function_precompose u
      (radial_polar_integrand radial_ball_data)) b2.
  apply: (injective_pushforward_integral_iff hL _ hInj b2).2.
  by rewrite hPush; exact: hP2.
have hc : c != 0 by rewrite expf_neq0 // pnatr_eq0.
have hScale := measure_integral_nonzero_scale hL hc hRefl.
have hAdd : extended_add b2 (c%:E * b2)%E = Some (b2 + c%:E * b2)%E.
  rewrite /extended_add; case: ifP=> // hd; exfalso; move/negbT: hd.
  rewrite /adde_def negb_and !negbK.
  have hcb : (0 <= c%:E * b2)%E.
    by rewrite mule_ge0 // lee_fin exprn_ge0 // ler0n.
  case/orP=> /andP [hx hy]; first by move: hcb; rewrite (eqP hy).
  by move: hb20; rewrite (eqP hx).
have hQ := measure_integral_add hL hP2 hScale hAdd.
apply: (measure_integral_monotone hL hP1 hQ).
apply: (@measure_null_subset R R L hL _ [set rho]); last first.
  exact: lebesgue_scalar_singleton.
move=> r hr'; apply: contrapT=> hne; apply: hr'.
by apply: radial_reflected_majorant_le; apply/eqP.
Qed.

End RadialPolarComparison.
