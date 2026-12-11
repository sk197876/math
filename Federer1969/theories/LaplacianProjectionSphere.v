(** Federer (1969), 5.2.10, p. 546: the integrals over S^(m-1) used in
    John's formulae. For w in R^m,
      int_{S^(m-1)} |u . w| dH^(m-1) u = beta_1(m,1) H^(m-1)(S^(m-1)) |w|,
    by 1.7.4 and 2.7.16(6), and, for w <> 0,
      int_{S^(m-1)} log|u . w| dH^(m-1) u
        = H^(m-1)(S^(m-1)) log|w| + int_{S^(m-1)} log|u_1| dH^(m-1) u,
    with the integral on the right existing. Federer integrates over
    O*(m,1); the transport from S^(m-1) to O*(m,1) is in
    LaplacianProjectionDual.v. An integrand over S^(m-1) is written as the
    total function equal to it on S^(m-1) and to 0 elsewhere. The
    constant beta_1(m,1) is [projection_beta R m 1 hm 1%:E] of 2.7.16(6);
    the link with the integrals over S^(m-1) is through the Gamma
    quotients of 3.2.13, p. 251. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerProductUP InnerNorm InnerMetric OrthogonalMaps
  HilbertFormCompactness
  EuclideanCoordinateMetric CoordinateProjection RealNormUP NormRegularity
  HausdorffMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralAlmostEquality
  MeasureIntegralGraphEquivalence MeasurableFunctionUP
  MeasurableRealEmbedding MeasurableGraphEquivalence PartialFunctionUP
  PartialFunctionBasic
  SummableRealFunctionUP SummableRealArithmetic RealSubsetIntegralGraph
  VectorDaniellPairingMeasurability InvariantRealIntegral RealPower
  RealExponentialSealed RealExponentialLaws EulerGamma
  EulerGammaHalfParameters SphereCoordinateParameters SphereCoordinateMoment
  SphereGammaMass ProjectionBeta ProjectionBetaOneGamma
  UnitVectorOrthogonalMap SphereIntegralRotation SphereIntegralWeight
  SphereIntegralProfile SphereIntegralMomentForm
  LaplacianConvolutionCritical.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [euler_gamma_congr]: Federer 3.2.13, p. 250: Gamma(s)
    depends only on s. *)
Lemma euler_gamma_congr (R : realType) (s s' : R) (hs : 0 < s)
    (hs' : 0 < s') : s = s' -> euler_gamma hs = euler_gamma hs'.
Proof. by move=> e; subst s'; exact: euler_gamma_proof_irrelevant. Qed.

Section ProjectionSphere.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation N := (inner_norm ip).
Local Notation M := (inner_metric_space ip).
Local Notation H := (@hausdorff_measure R M (m - 1)).
Local Notation hH := (@hausdorff_measure_is_measure R M (m - 1)).
Local Notation S := ([set u : X | N u = 1]).
Local Notation log := (@RealExponential.logarithm R).
Local Notation Gh := (euler_gamma_half R).
Local Notation cut F := (fun u : X => if pselect (S u) then F u else 0).
Local Notation beta hm := (@projection_beta R m 1 hm 1%:E).

(** Source for [sphere_total_integral]: Federer 2.4.10, p. 85: the
    integral over S^(m-1) is the integral of the function extended by 0
    off S^(m-1). *)
Lemma sphere_total_integral (F : X -> R) (z : \bar R) :
  is_measure_subset_integral H S (real_total_integrand F) z <->
  is_measure_integral H (real_total_integrand (cut F)) z.
Proof. by apply: real_subset_integral_total=> u hu; case: pselect. Qed.

(** Source for [sphere_mass_gamma]: Federer 3.2.13, p. 251:
    H^(m-1)(S^(m-1)) = 2 Gamma(1/2)^m / Gamma(m/2). *)
Lemma sphere_mass_gamma (hm : (0 < m)%N) :
  sphere_mass R m =
    2 * Gh ^+ m / euler_gamma (@positive_dimension_half R m hm).
Proof.
have h := @hausdorff_unit_sphere_gamma_mass R m hm.
by rewrite (sphere_massE R hm) in h; case: h.
Qed.

(** Source for [beta_sphere_mass]: Federer 3.2.13, p. 251, with
    2.7.16(6): beta_1(m,1) H^(m-1)(S^(m-1)) is the Gamma quotient of
    int_{S^(m-1)} |u_1| dH^(m-1) u. *)
Lemma beta_sphere_mass (hm : (0 < m)%N) (ht : -1 < (1 : R)) :
  beta hm * sphere_mass R m =
    2 * euler_gamma (positive_coordinate_moment_parameter ht) * Gh ^+ (m - 1)
      / euler_gamma (@positive_coordinate_moment_denominator R m 1 hm ht).
Proof.
have h1 : (1 : R) <= 1 by [].
have hB := @projection_beta_one_gamma_formula R m hm 1 h1.
have hb0 : (0 < beta hm) by exact: projection_beta_positive.
rewrite real_power_one_exponent ?ltW // in hB.
rewrite hB sphere_mass_gamma.
rewrite (euler_gamma_proof_irrelevant
  (positive_coordinate_moment_parameter (projection_moment_range h1))
  (positive_coordinate_moment_parameter ht)).
rewrite (euler_gamma_proof_irrelevant
  (positive_coordinate_moment_denominator hm (projection_moment_range h1))
  (positive_coordinate_moment_denominator hm ht)).
have hGh : Gh != 0 by rewrite lt0r_neq0 // euler_gamma_positive.
have hGm : euler_gamma (@positive_dimension_half R m hm) != 0.
  by rewrite lt0r_neq0 // euler_gamma_positive.
have hGd : euler_gamma (positive_coordinate_moment_denominator hm ht) != 0.
  by rewrite lt0r_neq0 // euler_gamma_positive.
have hE : Gh ^+ m = Gh * Gh ^+ (m - 1).
  by rewrite -exprS subn1 prednK.
by rewrite hE; field; rewrite hGh hGm hGd.
Qed.

(** Source for [sphere_constant_integral]: Federer 3.2.13, p. 251:
    int_{S^(m-1)} 1 dH^(m-1) = H^(m-1)(S^(m-1)), from the moment with
    exponent 0. *)
Lemma sphere_constant_integral (hm : (0 < m)%N) :
  is_measure_integral H (real_total_integrand (cut (fun _ => 1)))
    (sphere_mass R m)%:E.
Proof.
have ht : -1 < (0 : R) by rewrite ltrN10.
have h := @hausdorff_unit_sphere_coordinate_moment R m hm (Ordinal hm) 0 ht.
have -> : sphere_mass R m =
    2 * euler_gamma (positive_coordinate_moment_parameter ht) *
      Gh ^+ (m - 1) /
      euler_gamma (@positive_coordinate_moment_denominator R m 0 hm ht).
  rewrite sphere_mass_gamma.
  rewrite (euler_gamma_congr (positive_coordinate_moment_parameter ht)
    (positive_real_half R)); last by rewrite add0r.
  rewrite (euler_gamma_congr (positive_coordinate_moment_denominator hm ht)
    (@positive_dimension_half R m hm)); last by rewrite add0r.
  have hGm : euler_gamma (@positive_dimension_half R m hm) != 0.
    by rewrite lt0r_neq0 // euler_gamma_positive.
  have hE : Gh ^+ m = Gh * Gh ^+ (m - 1).
    by rewrite -exprS subn1 prednK.
  by rewrite hE /euler_gamma_half; field.
apply/sphere_total_integral; move: h.
have -> : (fun u : X => real_power `|u (Ordinal hm)| 0) = (fun _ => 1).
  by apply: funext=> u; rewrite real_power_zero_exponent.
by [].
Qed.

(** Source for [sphere_abs_coordinate]: Federer 5.2.10, p. 546, with
    1.7.4, 2.7.16(6) and 3.2.13, p. 251:
    int_{S^(m-1)} |u_i| dH^(m-1) u = beta_1(m,1) H^(m-1)(S^(m-1)). *)
Lemma sphere_abs_coordinate (hm : (0 < m)%N) (i : 'I_m) :
  is_measure_integral H (real_total_integrand (cut (fun u => `|u i|)))
    (beta hm * sphere_mass R m)%:E.
Proof.
have ht : -1 < (1 : R) by lra.
have h := @hausdorff_unit_sphere_coordinate_moment R m hm i 1 ht.
rewrite -(beta_sphere_mass hm ht) in h.
apply/sphere_total_integral; move: h.
have -> : (fun u : X => real_power `|u i| 1) = (fun u => `|u i|).
  by apply: funext=> u; rewrite real_power_one_exponent.
by [].
Qed.

(** Source for [sphere_orthogonal_rotation]: Federer 5.2.10, p. 546,
    "there exists g in O(m) with g(w) = |w| e_1": H^(m-1) and S^(m-1) are
    invariant under orthogonal maps (2.10.11, p. 176). *)
Lemma sphere_orthogonal_rotation (f : {linear X -> X}) (F : X -> R) (a : R) :
  is_orthogonal_map dot dot f ->
  is_measure_integral H (real_total_integrand (cut F)) a%:E ->
  is_measure_integral H (real_total_integrand (cut (fun u => F (f u)))) a%:E.
Proof.
move=> hf hi.
pose g := hom_of_linear f.
have hg : is_orthogonal_map dot dot (hom_as_linear g).
  by move=> x y; rewrite !hom_as_linearE !hom_of_linearE; exact: hf.
have hP := @orthogonal_hausdorff_pushforward R m (m - 1) g hg.
have hInj : injective (g : M -> M).
  exact: (orthogonal_map_injective ip ip hf).
have h := invariant_real_total_integral hH hInj hP hi.
move: h; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> u /=.
have hN : N (g u) = N u := orthogonal_norm_preserved u hg.
by rewrite hN.
Qed.

(** Source for [dot_scalel]: Federer 1.7.1, p. 28: (a v) . u = a (v . u). *)
Lemma dot_scalel (a : R) (v u : X) : dot (a *: v) u = a * dot v u.
Proof.
rewrite /euclidean_inner_product mulr_sumr; apply: eq_bigr=> i _.
by rewrite ffunE mulrA.
Qed.

(** Source for [unit_direction]: Federer 5.2.10, p. 546: every w is
    |w| v with |v| = 1. *)
Lemma unit_direction (hm : (0 < m)%N) (w : X) :
  exists v : X, N v = 1 /\ w = N w *: v.
Proof.
have [->|hw] := eqVneq w 0.
  exists (@coordinate_basis R m (Ordinal hm)).
  split; first exact: euclidean_coordinate_unit_norm.
  by rewrite (real_seminorm_zero (inner_norm_real_norm ip).1) scale0r.
have hN : 0 < N w by rewrite (inner_norm_gt0 ip).
exists ((N w)^-1 *: w); split; last by rewrite scalerA mulfV ?gt_eqF // scale1r.
rewrite (real_seminorm_scale (inner_norm_real_norm ip).1) ger0_norm.
  by rewrite mulVf // gt_eqF.
by rewrite invr_ge0 ltW.
Qed.

(** Source for [sphere_coordinate_rotation]: Federer 5.2.10, p. 546:
    for |v| = 1 there is an orthogonal g with g(v) = e_i, hence
    (g u)_i = u . v. *)
Lemma sphere_coordinate_rotation (hm : (0 < m)%N) (i : 'I_m) (v : X)
    (phi : R -> R) (a : R) :
  N v = 1 ->
  is_measure_integral H (real_total_integrand (cut (fun u => phi (u i))))
    a%:E ->
  is_measure_integral H (real_total_integrand (cut (fun u => phi (dot v u))))
    a%:E.
Proof.
move=> hv hi.
have he := @euclidean_coordinate_unit_norm R m i.
have [f [hf hfv]] := unit_vector_orthogonal_map_exists hm hv he.
have h := sphere_orthogonal_rotation hf hi.
move: h; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> u /=.
by rewrite -euclidean_inner_basis -hfv hf (inner_symmetric ip).
Qed.

(** Source for [sphere_dot_abs_integral]: Federer 5.2.10, p. 546:
    int_{S^(m-1)} |w . u| dH^(m-1) u = beta_1(m,1) H^(m-1)(S^(m-1)) |w|. *)
Lemma sphere_dot_abs_integral (hm : (0 < m)%N) (w : X) :
  is_measure_integral H (real_total_integrand (cut (fun u => `|dot w u|)))
    (beta hm * sphere_mass R m * N w)%:E.
Proof.
have [v [hv hw]] := unit_direction hm w.
have h := sphere_coordinate_rotation (phi := fun s => `|s|) hm hv
  (sphere_abs_coordinate hm (Ordinal hm)).
have hs := real_total_integral_scale hH (N w) h.
rewrite mulrC; move: hs.
congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> u /=; case: pselect=> hu; last by rewrite mulr0.
rewrite {2}hw dot_scalel normrM ger0_norm //.
exact: inner_norm_nonnegative.
Qed.
(** Source for [real_total_almost_agreement]: Federer 2.4.10, p. 85:
    functions which agree off an H^(m-1) null set have the same
    integral. *)
Lemma real_total_almost_agreement (f g : X -> R) (Z : set X) (a : \bar R) :
  H Z = 0 -> (forall u, ~ Z u -> f u = g u) ->
  is_measure_integral H (real_total_integrand f) a ->
  is_measure_integral H (real_total_integrand g) a.
Proof.
move=> hZ hfg hi; apply: (measure_integral_almost_equal hH hi).
rewrite /measure_almost_equal /measure_almost_everywhere.
apply: (measure_null_subset hH _ hZ)=> u hu; apply: contrapT=> hZu.
apply: hu; exists (f u)%:E.
by split; apply/real_total_integrand_graph; rewrite ?hfg.
Qed.

(** Source for [sphere_log_coordinate]: Federer 5.2.10, p. 546, with
    5.2.9, p. 545: u |-> log|u_i| is H^(m-1) summable over S^(m-1), since
    |log s| <= 2 (s^(-1/2) + s^(1/2)) for s > 0 and
    H^(m-1)(S^(m-1) /\ {u : u_i = 0}) = 0. *)
Lemma sphere_log_coordinate (i : 'I_m) :
  exists c : R, is_measure_integral H
    (real_total_integrand (cut (fun u => log `|u i|))) c%:E.
Proof.
have hz := @kernel_profile_class_zero R 0 0 1.
have hMeas := sphere_coordinate_weight_measurable i hz.
pose e : R := 1 / 2.
have he : 0 < e by rewrite /e; lra.
have hb : 0 <= `|1 : R| / e by rewrite divr_ge0 // ltW.
have ht1 : -1 < (0 : R) by lra.
have ht2 : -1 < 0 - e by rewrite /e; lra.
have ht3 : -1 < 0 + e by rewrite /e; lra.
have [b hb'] : summable_real_functions H
    (fun w => `|sphere_coordinate_weight i (kernel_profile 0 0 1) w|).
  apply: (sphere_coordinate_weight_summable i hz (normr_ge0 0) hb hb ht1 ht2
    ht3)=> s hs.
  exact: kernel_profile_bound.
have hMeasR : is_measure_measurable_function H (real_total_integrand
    (sphere_coordinate_weight i (kernel_profile 0 0 1))).
  have h := measurable_total_real_embedding hH hMeas.
  apply: (measurable_function_graph_equivalent _ h)=> x z.
  by rewrite real_total_integrand_graph.
have [c [hc _]] := real_total_dominated_integral hH hMeasR hb'
  (fun x => lexx _).
have hZ := @sphere_coordinate_zero_null R m i.
exists c; move: hc; apply: (real_total_almost_agreement hZ).
move=> u hu; rewrite /sphere_coordinate_weight; case: pselect=> hS //.
have -> : (u i == 0) = false by apply/negbTE/eqP=> h0; apply: hu; split.
by rewrite /kernel_profile real_power_zero_exponent mul1r add0r mul1r.
Qed.

(** Source for [sphere_log_dot]: Federer 5.2.10, p. 546: for w <> 0,
      int_{S^(m-1)} log|w . u| dH^(m-1) u
        = H^(m-1)(S^(m-1)) log|w| + int_{S^(m-1)} log|u_i| dH^(m-1) u,
    since w = |w| v with |v| = 1, by rotation and since
    {u in S^(m-1) : w . u = 0} is H^(m-1) null. *)
Lemma sphere_log_dot (hm : (0 < m)%N) (i : 'I_m) (c : R) (w : X) :
  w != 0 ->
  is_measure_integral H (real_total_integrand (cut (fun u => log `|u i|)))
    c%:E ->
  is_measure_integral H (real_total_integrand (cut (fun u => log `|dot w u|)))
    (sphere_mass R m * log (N w) + c)%:E.
Proof.
move=> hw hc.
have hN : 0 < N w by rewrite (inner_norm_gt0 ip).
have [v [hv hwv]] := unit_direction hm w.
have hr := sphere_coordinate_rotation (phi := fun s => log `|s|) hm hv hc.
have hk := real_total_integral_scale hH (log (N w))
  (sphere_constant_integral hm).
have hs := real_total_integral_add hH hk hr.
rewrite mulrC; apply: (real_total_almost_agreement (sphere_hyperplane_null hw)
  _ hs).
move=> u hu /=; case: pselect=> hS; last by rewrite mulr0 addr0.
have hd : dot v u != 0.
  apply/eqP=> h0; apply: hu; split=> //.
  by rewrite hwv dot_scalel h0 mulr0.
have hd' : 0 < `|dot v u| by rewrite normr_gt0.
by rewrite mulr1 {2}hwv dot_scalel normrM (gtr0_norm hN)
  real_logarithm_product.
Qed.
End ProjectionSphere.
