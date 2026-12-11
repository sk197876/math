(** Allard (1972), proof of 5.2(2)(b), p. 447.
    A scalar test on the positive radial interval induces a
    vector field supported in the corresponding annulus.
    Apply 4.10(1) to the angular cut and use radial tangency
    to obtain its scalar first-variation identity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness MetricClosedBalls MetricSubsetBackground CoveringFamilyUP Hom
  RealMetricBackground RealNormUP NormRegularity NormDifferentialUP
  NormHigherCurveDerivativeUP CompactSupportFunctionUP
  CompactSupportFunctionLattice FunctionLatticeUP
  MeasureUP MeasureBasic MeasurePushforward MeasureRestriction MeasureAlmostUP MeasureAlmostBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardFirstVariationFunctional
  AllardLocalVarifolds AllardLocalFirstVariation AllardRadialSmoothTest
  AllardRadialSmoothLocalisation AllardConicalAngularCut
  AllardConicalRadialVariation AllardRadialCumulativeMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Import numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalAngularRadialTest.
Variables (R : realType) (n k : nat) (b : R).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation S := (real_line_metric R).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation KC := (@compactly_supported_continuous_functions R S).
Local Notation U := (@metric_open_ball R X (0 : X) b).
Local Notation A := (U `\` [set (0 : X)]).
Local Notation J := [set t : S | 0 < t < b].
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation nu := (@allard_local_total_first_variation R n k U V).
Variable f : X -> R^o.
Local Notation cone := (A `&` [set x : X | 0 < f x]).
Local Notation W := (measure_restrict ambient (pi @^-1` cone)).

Theorem allard_5_2_2_angular_radial_test (theta derivative : R^o -> R^o) :
  allard_local_varifold V -> (V setT < +oo)%E -> nu U = 0%E ->
  norm_class_all_orders hN hAbs A f ->
  (forall x t, A x -> 0 < t -> A (t *: x) -> f (t *: x) = f x) ->
  measure_almost_everywhere_on ambient (pi @^-1` U)
    [set z : GB | (set_val z.2 : Hom E E) z.1 = z.1] ->
  norm_class_all_orders hAbs hAbs setT theta -> KC theta -> KC derivative ->
  real_function_support theta `<=` J ->
  (forall t, has_norm_differential abs abs setT theta t
    (scalar_coefficient_linear_map (derivative t))) ->
  radon_value (allard_radial_mass_measure W)
    (fun t : S => t * derivative t+k%:R * theta t) = 0.
Proof.
move=> is_V finite_V stationary smooth_f homogeneous radial smooth_theta
  compact_theta compact_derivative local_theta diff_theta.
pose K := real_function_support theta.
have closed_K : closed K := @real_function_support_closed R S theta.
have a_zero : ~ K 0.
  by move=> at_zero; have /andP [] := local_theta 0 at_zero; rewrite ltxx.
have [r r0 small] := (metricType_numDomainType.nbhs_mdistP (0:S) (~` K)).1
  (open_nbhs_nbhs (conj (closed_openC closed_K) a_zero)).
have plateau t : 0 <= t < r -> theta t = theta 0.
  move=> /andP [t0 tr].
  have close : mdist (0:S) t < r.
    by change (`|0-t| < r); rewrite sub0r normrN ger0_norm.
  by rewrite (real_function_zero_off_support (small t close))
    (real_function_zero_off_support a_zero).
have [Dg test_g] := @allard_radial_test_field_from_profile R n theta derivative r
  r0 plateau smooth_theta compact_theta diff_theta.
pose g (x : X) := theta (N x) *: x.
pose spt := closure [set x : X | g x <> (0 : E)].
have compact_spt : @compact X spt := test_field_support_compact test_g.
have radius_cont : continuous (@allard_base_radius R n) :=
  @allard_base_radius_continuous R n.
have closed_radius : @closed X ((@allard_base_radius R n) @^-1` K).
  exact: (@preimage_closed X S _ _ (fun x _ => @radius_cont x) closed_K).
have spt_radius : spt `<=` (@allard_base_radius R n) @^-1` K.
  rewrite /spt ((closure_id _).1 closed_radius).
  apply: closureS=> x gx.
  apply: contrapT=> off_K; apply: gx.
  change (~ K (N x)) in off_K.
  by rewrite /g (real_function_zero_off_support off_K) scale0r.
have spt_A : spt `<=` A.
  move=> x gx; have /andP [pos_x small_x] : (0 < N x < b) :=
    local_theta (N x) (spt_radius x gx).
  split.
  - by change (is_true (mdist (0:X) x < b)); rewrite inner_metric_distanceE sub0r inner_normN.
  - by move=> zero_x; change (x = 0) in zero_x; move: pos_x; rewrite zero_x inner_norm0 ltxx.
have open_U : open U := metric_open_ball_open (0:X) b.
have spt_U : spt `<=` U by move=> x gx; exact: (spt_A x gx).1.
have [chi [Dchi [H [C [M cutoff]]]]] :=
  @allard_radial_smooth_localisation R n U spt open_U compact_spt spt_U.
have [[open_H [spt_H on_H]] [compact_C [C_U off_C]] _ _ _] := cutoff.
have H_C : H `<=` C.
  move=> x Hx; apply: contrapT=> off.
  have bad : (1 : R) = 0 := eq_trans (esym (on_H x Hx)) (off_C x off).1.
  by move/eqP: bad; rewrite oner_eq0.
have spt_C : spt `<=` interior C.
  by move=> x gx; exact: (filterS H_C (open_nbhs_nbhs (conj open_H (spt_H x gx)))).
have [is_W zero] := @allard_5_2_2_radial_angular_cut R n k U V f
  theta Dg C open_U is_V finite_V stationary smooth_f homogeneous radial
  test_g compact_C C_U spt_C spt_A.
have tangent_W : measure_almost_everywhere W
    [set z : GB | (set_val z.2 : Hom E E) z.1 = z.1].
  rewrite /measure_almost_everywhere /measure_almost_everywhere_on /measure_restrict in radial *.
  have measure_ambient := @measure_pushforward_is_measure R L GB
    (set_val : L -> GB) V is_V.1.
  apply: (measure_null_subset measure_ambient _ radial).
  by move=> z [[[in_U _] _] off_plane].
have KC_scaled : KC (fun t : S => t * derivative t).
  split.
  - move=> t; exact: (@continuousM R S id derivative t cvg_id (compact_derivative.1 t)).
  - by apply: (compact_support_unary_operation compact_derivative.2)=> t ->; rewrite mulr0.
have KC_test := function_lattice_add (@compactly_supported_continuous_functions_lattice R S)
  KC_scaled (compactly_supported_real_scale k%:R compact_theta).
exact: (@allard_5_2_2_radial_variation_zero R n k W theta derivative Dg r
  is_W r0 plateau diff_theta test_g tangent_W zero KC_test).
Qed.

End ConicalAngularRadialTest.
