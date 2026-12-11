(** Allard (1972), 5.1(1), pp. 443–445, and 4.10(1), pp. 441–442, for a
    varifold V in an open set U of R^n whose first variation is a Radon
    measure on U, with δV(κ(V, a, t)) and δV(χ g) defined by 4.3(2)
    through the function η(V; ·) of [AllardLocalFirstVariationRepresentation].
    The earlier forms [allard_5_1_1] and [allard_4_10_1_open] assert the
    existence of, respectively assume, some field with the property 4.3(2);
    here η is any field with that property ([allard_5_1_1_field]) or the
    chosen field η(V; ·) = [allard_local_eta] ([allard_5_1_1_eta],
    [allard_4_10_1_open_eta]), and the integrals are taken with respect to
    ‖δV‖ itself.

    Proof of [allard_5_1_1_field]. As in [allard_5_1_1], the radial
    localisation [allard_radial_local_varifold] gives a varifold W in R^n
    which agrees with V, and ‖δW‖ with ‖δV‖, over an open set H containing
    B(a, s), and [allard_5_1_1_euclidean] gives the formula for W with a
    field η_W of 4.3(2) for W. The fields η and η_W agree ‖δW‖ almost
    everywhere on H ([local_polar_field_transfer],
    [allard_4_3_2_local_unique]), so the integrals of κ(V, a, t) • η and
    κ(V, a, t) • η_W agree, since κ(V, a, t) vanishes off B(a, t).

    Divergences, as in [allard_5_1_1]: the hypothesis
    s < dist(a, R^n ~ U) is written B(a, s) ⊆ U, which is equivalent for
    open U, and dist(a, spt ‖V‖) < r is written with a point of the
    support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals
  constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerProductUP Bilinear Hom HomInner FiniteCoordinates HilbertFormCompactness RealNormUP
  RealMetricBackground MetricClosedBalls MetricSubsetBackground EuclideanClosedBallCompact
  NormDifferentialUP NormRegularity DifferentialGradientUP LebesgueScalarMeasure MeasureUP
  MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasurePushforward PushforwardMeasurableSets
  MeasureRestriction RadonBorelRegularity MeasureSupportUP MeasureSupport MeasureSubsetIntegral
  RadonMeasureUP MeasureIntegralUP PartialFunctionUP SummableRealFunctionUP
  RealExponentialSealed.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariation
  AllardFirstVariationFunctional AllardWeakTopology AllardLocalVarifolds
  AllardLocalFirstVariation AllardRadialLocalVarifold AllardLocalIntegralAgreement
  AllardMonotonicityIdentity AllardMonotonicityFormula AllardSuperlevelVariation
  AllardSuperlevelVariationOpen AllardSliceVariationStatement
  AllardLocalFirstVariationRepresentation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalRepresentationCorollaries.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation hAbs := (scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation cb := (@metric_closed_ball R X).
Local Notation inner := (@euclidean_inner_product R n).
Local Notation rt := real_total_integrand.
Local Notation spt g := (closure [set y : X | g y <> (0 : E)]).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation variation := (@allard_local_total_first_variation R n k U V).
Local Notation mu := (varifold_weight ambient).
Local Notation cut V C := (@allard_local_base_cut R n k U V C).

(** Source for [allard_5_1_1_field]: Allard 5.1(1), p. 443: suppose
    V ∈ V_k(U), ‖δV‖ is a Radon measure on U, a ∈ U and
    dist(a, spt ‖V‖) < r < s < dist(a, R^n ~ U). Then, with
    E(ρ) = exp ∫_r^ρ δV(κ(V, a, t)) dL^1 t for r ≤ ρ ≤ s,
    s^(-k) ‖V‖ B(a, s) E(s) − r^(-k) ‖V‖ B(a, r)
      = ∫_{(x,S) : r < |x−a| ≤ s} |x−a|^(-k-2) |S_perp(x−a)|^2 E(|x−a|) dV(x, S).
    Here δV(κ(V, a, t)) = rate(t) = ∫ κ(V, a, t)(x) • η(x) d‖δV‖ x by 4.3(2),
    for any field η with the property 4.3(2), and u(t) = ∫_r^t rate dL^1,
    so that E = exp ∘ u. Direct formalisation, with the divergences of the
    module header. *)
Theorem allard_5_1_1_field (a : X) (r s : R) (eta : E -> E) :
  open U -> @allard_local_varifold R n k U V ->
  (forall C : set X, compact C -> C `<=` U -> (variation C < +oo)%E) ->
  @allard_local_polar_field R n k U V eta ->
  (exists x : X, measure_support mu x /\ mdist a x < r) -> r < s -> cb a s `<=` U ->
  exists (rate u : R -> R) (c : R),
    [/\ forall t, r <= t <= s -> is_measure_integral variation
          (rt (fun x : X => inner (allard_5_1_kappa mu a t x) (eta x))) (rate t)%:E,
      forall t, r <= t <= s ->
        is_measure_subset_integral lambda `[r,t] (rt rate) (u t)%:E,
      is_measure_integral ambient (rt (allard_5_1_annulus a r s u)) c%:E &
      (s^+k)^-1 * fine (mu (cb a s)) * exp (u s) - (r^+k)^-1 * fine (mu (cb a r)) = c].
Proof.
move=> open_U is_V finite_local field [x [x_support x_r]] rs cb_U.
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
have [eta_W [rate [u [c [[bound_W meas_W rep_W] kappa_integrals integrals annulus_W
    balance]]]]] := @allard_5_1_1_euclidean R n k W a r s is_W radon_delta r0 rs
  (ex_intro _ x (conj support_W x_r)).
have measure_delta := total_first_variation_is_measure is_W.
have measure_nu := allard_local_total_first_variation_is_measure is_V.
have rep_eta := local_polar_field_transfer is_V is_W radon_delta open_H H_U same_W
  same_delta field.
have rep_etaW := open_polar_representation_global H is_W bound_W meas_W rep_W.
have ae := allard_4_3_2_local_unique is_W radon_delta open_H rep_eta rep_etaW.
have ae_nu : measure_almost_everywhere variation [set y | H y -> eta y = eta_W y].
  by rewrite -almost_everywhere_onE /measure_almost_everywhere_on -same_delta.
have cb_mono t : t <= s -> cb a t `<=` cb a s.
  by move=> ts y hy; exact: le_trans hy ts.
have massE t : t <= s -> varifold_weight W (cb a t) = mu (cb a t).
  by move=> ts; rewrite (same_weight (cb a t) (subset_trans (cb_mono t ts) cb_H)).
have open_piH : open (pi @^-1` H).
  by move/continuousP: (@grassmann_bundle_point_continuous R n k); apply.
have to_ambient (f : GB -> R) (v : \bar R) : (forall z, ~ (pi @^-1` H) z -> f z = 0) ->
    is_measure_integral W (rt f) v -> is_measure_integral ambient (rt f) v.
  move=> supported.
  apply: (allard_local_integral_agreement (varifold_measure is_W) _
    (radon_open_measurable (varifold_radon is_W) open_piH)
    (allard_ambient_open_measurable is_V open_piH) same_W supported v).1.
  exact: measure_pushforward_is_measure is_V.1.
exists rate, u, c; split=> //.
- move=> t inside; have /andP [_ ts] := inside.
  have same_kappa : allard_5_1_kappa (varifold_weight W) a t = allard_5_1_kappa mu a t.
    by apply: funext=> y; rewrite /allard_5_1_kappa (massE t ts).
  have integral := kappa_integrals t inside; rewrite same_kappa in integral.
  have kappa0 y : ~ H y -> allard_5_1_kappa mu a t y = 0.
    move=> nHy; rewrite /allard_5_1_kappa; case: ifP=> // inside_y.
    by exfalso; apply: nHy; exact: cb_H _ (cb_mono t ts y inside_y).
  have off_H y : ~ H y -> inner (allard_5_1_kappa mu a t y) (eta_W y) = 0.
    by move=> nHy; rewrite (kappa0 y nHy) (bil0l (inner_bilinear P)).
  have integral_nu := (allard_local_integral_agreement measure_delta measure_nu
    (radon_open_measurable radon_delta open_H) (slice_local_variation_measurable is_V open_H)
    same_delta off_H _).1 integral.
  apply: (slice_almost_integral measure_nu ae_nu _ integral_nu)=> y same_y.
  case: (pselect (H y))=> [Hy|nHy]; first by rewrite (same_y Hy).
  by rewrite (kappa0 y nHy) !(bil0l (inner_bilinear P)).
- apply: to_ambient annulus_W=> z outside.
  rewrite /allard_5_1_annulus; case: ifP=> // /andP [_ zs].
  by exfalso; apply: outside; exact: cb_H _ zs.
- by rewrite -balance !massE ?(ltW rs).
Qed.

(** Source for [allard_5_1_1_eta]: Allard 5.1(1), p. 443, with η = η(V; ·)
    of 4.3 ([allard_local_eta]); no hypothesis on η remains. Direct
    formalisation, with the divergences of the module header. *)
Theorem allard_5_1_1_eta (a : X) (r s : R) :
  open U -> @allard_local_varifold R n k U V ->
  (forall C : set X, compact C -> C `<=` U -> (variation C < +oo)%E) ->
  (exists x : X, measure_support mu x /\ mdist a x < r) -> r < s -> cb a s `<=` U ->
  exists (rate u : R -> R) (c : R),
    [/\ forall t, r <= t <= s -> is_measure_integral variation
          (rt (fun x : X =>
            inner (allard_5_1_kappa mu a t x) (@allard_local_eta R n k U V x))) (rate t)%:E,
      forall t, r <= t <= s ->
        is_measure_subset_integral lambda `[r,t] (rt rate) (u t)%:E,
      is_measure_integral ambient (rt (allard_5_1_annulus a r s u)) c%:E &
      (s^+k)^-1 * fine (mu (cb a s)) * exp (u s) - (r^+k)^-1 * fine (mu (cb a r)) = c].
Proof.
move=> open_U is_V finite_local.
have [field _] := allard_local_etaP open_U is_V finite_local.
exact: allard_5_1_1_field open_U is_V finite_local field.
Qed.

(** Source for [allard_4_10_1_open_eta]: Allard 4.10(1), pp. 441–442;
    blueprint al:4.10(1), with δV(χ g) = ∫ χ(x) g(x) • η(V; x) d‖δV‖ x by
    4.3(2) for η(V; ·) = [allard_local_eta]: the statement of
    [allard_4_10_1_open] without its hypothesis on η. Direct formalisation,
    in the representation of [AllardSuperlevelVariationOpen]. *)
Theorem allard_4_10_1_open_eta (f : X -> R^o) (r : R) (g : E -> E) (Dg : E -> Hom E E)
    (C O : set X) (Df : E -> Hom E R^o) (gradf : E -> E) :
  open U -> @allard_local_varifold R n k U V ->
  (forall D : set X, compact D -> D `<=` U -> (variation D < +oo)%E) ->
  (forall x, U x -> {for x, continuous (f : X -> S)}) ->
  is_first_variation_test_field setT g Dg ->
  compact C -> C `<=` U -> spt g `<=` interior C -> open O -> O `<=` U ->
  U `&` measure_support mu `&` [set x | f x = r] `&` spt g `<=` O ->
  norm_class_all_orders hN hAbs O f ->
  (forall x, O x -> has_norm_differential N abs O f x (Df x)) ->
  (forall x, O x -> is_differential_gradient inner (Df x) (gradf x)) ->
  @allard_local_varifold R n k U (allard_superlevel_varifold V f r) /\
  exists (a l d : R) (I : R -> R),
    [/\ is_measure_integral variation
          (rt (fun x : X => (if r < f x then 1 else 0) *
            inner (g x) (@allard_local_eta R n k U V x))) a%:E,
      0 < d,
      forall h, 0 < h < d ->
        is_measure_subset_integral ambient [set z : GB | r < f z.1 < r + h]
          (rt (fun z : GB => inner ((set_val z.2 : Hom E E) (g z.1)) (gradf z.1))) (I h)%:E,
      h^-1 * I h @[h --> 0^'+] --> l &
      a = first_variation (cut (allard_superlevel_varifold V f r) C) Dg + l].
Proof.
move=> open_U is_V finite_V.
have [[_ _ rep] _] := allard_local_etaP open_U is_V finite_V.
exact: allard_4_10_1_open open_U is_V finite_V rep.
Qed.

End LocalRepresentationCorollaries.
