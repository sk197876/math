(** Allard (1972), 5.1(1), pp. 443–445, for a varifold V in an open set
    U of R^n whose first variation is a Radon measure on U. A smooth
    localisation ([AllardRadialLocalVarifold]) gives a varifold W over
    R^n which agrees with V, together with its weight and total
    variation, over an open neighbourhood of B(a, s) in U. The
    Euclidean formula for W ([allard_5_1_1_euclidean]) then gives the
    formula for V.

    Divergences. The polar field eta of 4.3(2) is not formalised for
    varifolds in an open set U; the statement asserts the existence of
    a field eta with |eta| <= 1 which represents delta V by 4.3(2) on
    the test fields with support in B(a, s); this suffices for
    delta V(kappa(V,a,t)), r <= t <= s. The integrals with respect to
    ||delta V|| are written with respect to ||delta V|| restricted to
    B(a, s); the integrands vanish off B(a, s). The hypothesis
    s < dist(a, R^n ~ U) is written B(a, s) ⊆ U,
    which is equivalent for open U, and dist(a, spt ||V||) < r is
    written with a point of the support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals
  constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerProductUP Bilinear Hom HomInner FiniteCoordinates TensorUP HilbertFormCompactness
  MetricClosedBalls MetricSubsetBackground EuclideanClosedBallCompact RealMetricBackground
  LebesgueScalarMeasure MeasureUP MeasureBasic MeasureAlmostBasic MeasurePushforward
  PushforwardMeasurableSets MeasureRestriction RadonBorelRegularity MeasureSupportUP
  MeasureSupport MeasureSubsetIntegral RadonMeasureUP MeasureIntegralUP
  MeasureIntegralGraphEquivalence PartialFunctionUP SummableRealFunctionUP
  RealExponentialSealed.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariation
  AllardFirstVariationFunctional AllardWeakTopology AllardLocalVarifolds
  AllardLocalFirstVariation AllardRadialLocalVarifold AllardLocalIntegralAgreement
  AllardRadialStieltjesIdentity AllardMonotonicityIdentity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardMonotonicityFormula.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation cb := (@metric_closed_ball R X).
Local Notation inner := (@euclidean_inner_product R n).
Local Notation spt g := (closure [set y : X | g y <> (0 : E)]).
Local Notation dvi := (@simplified_first_variation_integrand R n k).

Section Domain.
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation variation := (@allard_local_total_first_variation R n k U V).
Local Notation mu := (varifold_weight ambient).

Lemma allard_ambient_open_measurable (G : set GB) :
  @allard_local_varifold R n k U V -> open G -> measure_measurable ambient G.
Proof.
move=> [measure_V radon_V] open_G.
apply: pushforward_measurable_from_preimage.
apply: (radon_open_measurable radon_V).
by move/continuousP: (@metric_subset_inclusion_continuous R GB (pi @^-1` U)); apply.
Qed.

(** Source for [allard_5_1_1]: Allard 5.1(1), p. 443: suppose
    V in V_k(U), ||delta V|| is a Radon measure on U, a in U and
    dist(a, spt ||V||) < r < s < dist(a, R^n ~ U). Then, with
    E(rho) = exp int_r^rho delta V(kappa(V,a,t)) dL^1 t for r <= rho <= s,
    s^(-k) ||V|| B(a,s) E(s) - r^(-k) ||V|| B(a,r)
      = int_{(x,S) : r < |x-a| <= s} |x-a|^(-k-2) |S_perp(x-a)|^2 E(|x-a|) dV(x,S).
    Here delta V(kappa(V,a,t)) = rate(t) is defined by 4.3(2) and
    u(t) = int_r^t rate dL^1, so that E = exp o u. Direct formalisation,
    with the divergences of the module header. *)
Theorem allard_5_1_1 (a : X) (r s : R) :
  open U -> @allard_local_varifold R n k U V ->
  (forall C : set X, compact C -> C `<=` U -> (variation C < +oo)%E) ->
  (exists x : X, measure_support mu x /\ mdist a x < r) -> r < s -> cb a s `<=` U ->
  exists (eta : E -> E) (rate u : R -> R) (c : R),
    [ /\ (forall x, N (eta x) <= 1) /\
      (forall g Dg, is_first_variation_test_field setT g Dg -> spt g `<=` cb a s ->
        is_measure_integral (measure_restrict variation (cb a s))
          (real_total_integrand (fun x : X => inner (g x) (eta x)))
          (first_variation ambient Dg)%:E),
      (forall t, r <= t <= s -> is_measure_integral (measure_restrict variation (cb a s))
        (real_total_integrand (fun x : X => inner (allard_5_1_kappa mu a t x) (eta x)))
        (rate t)%:E) /\
      (forall t, r <= t <= s ->
        is_measure_subset_integral lambda `[r,t] (real_total_integrand rate) (u t)%:E),
      is_measure_integral ambient (real_total_integrand (allard_5_1_annulus a r s u)) c%:E &
      (s^+k)^-1 * fine (mu (cb a s)) * exp (u s) - (r^+k)^-1 * fine (mu (cb a r)) = c ].
Proof.
move=> open_U is_V finite_local [x [x_support x_r]] rs cb_U.
have r0 : 0 < r := le_lt_trans (mdist_ge0 a x) x_r.
have compact_cb := @euclidean_closed_metric_ball_compact R n a s.
have [W [H [is_W radon_delta [open_H [cb_H H_U]] same_W [same_weight same_delta]]]] :=
  @allard_radial_local_varifold R n k U V (cb a s) is_V open_U compact_cb cb_U finite_local.
have x_H : H x := cb_H x (ltW (lt_trans x_r rs)).
have support_W : measure_support (varifold_weight W) x.
  apply: (measure_support_neighborhood_law
    (measure_support_specification (varifold_weight W)) x).2.
  move=> G open_G Gx null_G.
  have open_GH := openI open_G open_H.
  have null_GH := @measure_null_subset R X (varifold_weight W) (allard_3_1 is_W).1 _ _
    (fun y (hy : (G `&` H) y) => hy.1) null_G.
  apply: ((measure_support_neighborhood_law
    (measure_support_specification mu) x).1 x_support (G `&` H) open_GH (conj Gx x_H)).
  by rewrite -(same_weight (G `&` H) (fun y hy => hy.2)).
have [eta [rate [u [c [[bound_eta _ represents] kappa_integrals integrals annulus_W balance]]]]] :=
  @allard_5_1_1_euclidean R n k W a r s is_W radon_delta r0 rs
    (ex_intro _ x (conj support_W x_r)).
have cb_mono t : t <= s -> cb a t `<=` cb a s.
  by move=> ts y hy; exact: le_trans hy ts.
have massE t : t <= s -> varifold_weight W (cb a t) = mu (cb a t).
  by move=> ts; rewrite (same_weight (cb a t) (subset_trans (cb_mono t ts) cb_H)).
have measure_delta := total_first_variation_is_measure is_W.
have measurable_cb := @radon_compact_measurable R X (total_first_variation W) measure_delta
  radon_delta _ compact_cb.
have delta_restrict : measure_restrict (total_first_variation W) (cb a s) =
    measure_restrict variation (cb a s).
  by apply: funext=> B; apply: same_delta=> y hy; exact: cb_H y hy.1.
have to_local (f : X -> R) (v : \bar R) : (forall y, ~ cb a s y -> f y = 0) ->
    is_measure_integral (total_first_variation W) (real_total_integrand f) v ->
    is_measure_integral (measure_restrict variation (cb a s)) (real_total_integrand f) v.
  move=> supported integral.
  have h := (allard_integral_on_support measure_delta measurable_cb supported v).1 integral.
  by rewrite delta_restrict in h.
have open_piH : open (pi @^-1` H).
  by move/continuousP: (@grassmann_bundle_point_continuous R n k); apply.
have to_ambient (f : GB -> R) (v : \bar R) : (forall z, ~ (pi @^-1` H) z -> f z = 0) ->
    is_measure_integral W (real_total_integrand f) v ->
    is_measure_integral ambient (real_total_integrand f) v.
  move=> supported.
  apply: (allard_local_integral_agreement (varifold_measure is_W) _
    (radon_open_measurable (varifold_radon is_W) open_piH)
    (allard_ambient_open_measurable is_V open_piH) same_W supported v).1.
  exact: measure_pushforward_is_measure is_V.1.
exists eta, rate, u, c; split=> //.
- split=> // g Dg test_g support_g.
  have off_H y : ~ cb a s y -> inner (g y) (eta y) = 0.
    move=> outside.
    have zero : g y = 0.
      apply: test_field_zero_off_support=> inside.
      exact: outside (support_g y inside).
    by rewrite zero (bil0l (inner_bilinear P)).
  have value : first_variation ambient Dg = first_variation W Dg.
    apply: radon_valueP; apply: to_ambient; last exact: first_variation_integral is_W test_g.
    move=> z outside; rewrite /simplified_first_variation_integrand.
    have zero : Dg z.1 = 0.
      apply: (test_field_differential_support test_g)=> inside.
      exact: outside (cb_H _ (support_g _ inside)).
    rewrite zero.
    by rewrite (bil0l (inner_bilinear (hom_inner_productP P P (@coordinate_basisP R n)))).
  by rewrite value; apply: to_local off_H (represents g Dg test_g).
- split=> // t inside.
  have /andP [_ ts] := inside.
  have same_kappa : allard_5_1_kappa (varifold_weight W) a t = allard_5_1_kappa mu a t.
    by apply: funext=> y; rewrite /allard_5_1_kappa (massE t ts).
  rewrite -same_kappa; apply: to_local (kappa_integrals t inside).
  move=> y outside; rewrite /allard_5_1_kappa; case: ifP=> [inside_y|_].
  + by exfalso; apply: outside; exact: cb_mono t ts y inside_y.
  + exact: (bil0l (inner_bilinear P)).
- apply: to_ambient annulus_W=> z outside.
  rewrite /allard_5_1_annulus; case: ifP=> // /andP [_ zs].
  by exfalso; apply: outside; exact: cb_H _ zs.
- by rewrite -balance !massE ?(ltW rs).
Qed.

(** Source for [allard_5_1_monotone_step]: proof of Allard 5.1(3),
    p. 446, and of blueprint new:mono: if V in V_k(U), ||delta V|| is a
    Radon measure on U, 0 < r < s, B(a,s) ⊆ U, ||V|| B(a,r) > 0,
    0 <= Lambda and ||delta V|| B(a,t) <= Lambda ||V|| B(a,t) for
    r <= t <= s, then
    r^(-k) ||V|| B(a,r) exp(Lambda r) <= s^(-k) ||V|| B(a,s) exp(Lambda s).
    Proof step. *)
Theorem allard_5_1_monotone_step (a : X) (r s Lambda : R) :
  open U -> @allard_local_varifold R n k U V ->
  (forall C : set X, compact C -> C `<=` U -> (variation C < +oo)%E) ->
  0 < r -> r < s -> cb a s `<=` U -> 0 < fine (mu (cb a r)) -> 0 <= Lambda ->
  (forall t, r <= t <= s -> (variation (cb a t) <= Lambda%:E * mu (cb a t))%E) ->
  (r^+k)^-1 * fine (mu (cb a r)) * exp (Lambda * r) <=
  (s^+k)^-1 * fine (mu (cb a s)) * exp (Lambda * s).
Proof.
move=> open_U is_V finite_local r0 rs cb_U mass_r Lambda0 bound.
have compact_cb := @euclidean_closed_metric_ball_compact R n a s.
have [W [H [is_W radon_delta [open_H [cb_H H_U]] _ [same_weight same_delta]]]] :=
  @allard_radial_local_varifold R n k U V (cb a s) is_V open_U compact_cb cb_U finite_local.
have cb_mono t : t <= s -> cb a t `<=` cb a s.
  by move=> ts y hy; exact: le_trans hy ts.
have massE t : t <= s -> varifold_weight W (cb a t) = mu (cb a t).
  by move=> ts; rewrite (same_weight (cb a t) (subset_trans (cb_mono t ts) cb_H)).
have deltaE t : t <= s -> total_first_variation W (cb a t) = variation (cb a t).
  by move=> ts; rewrite (same_delta (cb a t) (subset_trans (cb_mono t ts) cb_H)).
have step := @allard_5_1_monotone_step_euclidean R n k W a r s Lambda is_W radon_delta r0 rs.
rewrite !massE ?(ltW rs) // in step.
apply: step=> // t inside.
have /andP [_ ts] := inside.
by rewrite deltaE // massE //; exact: bound.
Qed.

End Domain.

End AllardMonotonicityFormula.
