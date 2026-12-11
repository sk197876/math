(** Allard (1972), proof of 5.1(1), pp. 444–445.
    Flatten the scalar profile near the origin and use
    the two uniform errors stated in the proof to pass
    the radial identity to an arbitrary smooth profile. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealMetricBackground RealNormUP NormRegularity NormDifferentialUP NormHigherCurveDerivativeUP
  CompactSupportFunctionUP CompactSupportFunctionLattice IntervalBumpFunctions FunctionLatticeUP
  MeasureUP MeasureBasic RadonMeasureUP MeasurableFunctionUP SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology AllardMeasureDerivative
  AllardFirstVariationFunctional AllardRadialCumulativeMeasures AllardRadialVariationCumulative
  AllardRadialSmoothTest AllardRadialStieltjesIdentity AllardRadialScalarCutoff AllardRadialProfileFlattening
  AllardRadialFlattenedTests AllardRadialScalarRegularity AllardRadialCompactError AllardRadialNormalError.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialGeneralProfile.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation KC := (@compactly_supported_continuous_functions R S).
Local Notation Df := (@scalar_coefficient_linear_map R R^o).

Local Lemma compact_radial_scale (f d : S -> R) :
  KC f -> KC d -> KC (fun t => t * d t + k%:R * f t).
Proof.
move=> hf hd.
have hd_t : KC (fun t => t * d t).
  split.
  - move=> t; exact: (@continuousM R S id d t cvg_id (hd.1 t)).
  - by apply: (compact_support_unary_operation hd.2)=> t ->; rewrite mulr0.
exact: (function_lattice_add (@compactly_supported_continuous_functions_lattice R S)
  hd_t (compactly_supported_real_scale k%:R hf)).
Qed.

Theorem allard_radial_general_profile_identity (V : set GB -> \bar R) :
  is_varifold V -> is_radon_measure (total_first_variation V) ->
  exists eta : E -> E,
    [ /\ forall x, N (eta x) <= 1,
      (forall v, is_measure_measurable_function (total_first_variation V)
        (real_total_integrand (fun x : X => @euclidean_inner_product R n v (eta x)))),
      allard_radial_polar_representation V eta &
      forall (theta derivative : R^o -> R^o),
        norm_class_all_orders hAbs hAbs setT theta -> KC theta ->
        (forall t, has_norm_differential abs abs setT theta t (Df (derivative t))) ->
        radon_value (allard_radial_mass_measure V) (fun t => t * derivative t + k%:R * theta t) -
        radon_value (allard_radial_normal_measure V) derivative =
        radon_value (allard_radial_positive_variation_measure eta (total_first_variation V)) theta -
        radon_value (allard_radial_negative_variation_measure eta (total_first_variation V)) theta ].
Proof.
move=> is_V radon_variation.
have [eta [bound_eta measurable_eta represents identity]] := allard_radial_constant_profile_identity is_V radon_variation.
exists eta; split; [exact bound_eta | exact measurable_eta | exact represents |].
move=> theta derivative smooth_theta compact_theta differential_theta.
have [compact_derivative [M [positive_M bound_derivative lipschitz_theta]]] :=
  allard_radial_compact_scalar_bounds smooth_theta compact_theta differential_theta.
have [dchi [D [positive_D range_chi plateau_chi off_chi [smooth_chi [bound_dchi differential_chi]]]]] :=
  allard_radial_scalar_cutoff_laws R.
pose chi := @allard_radial_scalar_cutoff R.
have bound_chi t : `|chi t| <= 1.
  have /andP [nonnegative upper] := range_chi t.
  by rewrite ger0_norm.
pose mass := allard_radial_mass_measure V.
pose normal := allard_radial_normal_measure V.
pose pos := allard_radial_positive_variation_measure eta (total_first_variation V).
pose neg := allard_radial_negative_variation_measure eta (total_first_variation V).
have [[measure_mass radon_mass] [measure_normal radon_normal]] := allard_radial_cumulative_measures_radon is_V.
have [[measure_pos radon_pos] [measure_neg radon_neg]] := allard_radial_variation_measures_radon
  (total_first_variation_is_measure is_V) radon_variation bound_eta measurable_eta.
pose scale t := t * derivative t + k%:R * theta t.
have compact_scale : KC scale := compact_radial_scale compact_theta compact_derivative.
pose K : set S := (real_function_support theta `|` real_function_support derivative) `|`
  [set t : S | (-2 <= t) && (t <= 2)].
have compact_K : compact K := compactU (compactU compact_theta.2 compact_derivative.2) (@segment_compact R (-2) 2).
have closed_K : closed K := compact_closed (@metric_hausdorff R S) compact_K.
have off_K t : ~ K t -> theta t = 0 /\ derivative t = 0 /\ 2 < `|t|.
  move=> off; split.
  - by apply: real_function_zero_off_support=> h; apply: off; left; left.
  - split.
    + by apply: real_function_zero_off_support=> h; apply: off; left; right.
    + rewrite ltNge; apply/negP=> h; apply: off; right.
      by move: h; rewrite ler_norml.
pose M0 := 2*M.
pose M1 := 2*((2*D+1)*M).
pose C := (M1+k%:R*M0)*fine (mass K) + M1*fine (mass K) + M0*fine (pos K) + M0*fine (neg K).
have M0_0 : 0 <= M0 by rewrite /M0 mulr_ge0 ?ler0n ?ltW.
have M1_0 : 0 <= M1.
  apply: mulr_ge0 (ler0n R 2) _.
  apply: mulr_ge0 _ (ltW positive_M).
  exact: addr_ge0 (mulr_ge0 (ler0n R 2) (ltW positive_D)) ler01.
have K_0 (mu : set S -> \bar R) : is_measure mu -> is_radon_measure mu -> 0 <= fine (mu K).
  move=> hm hr.
  have finite : mu K \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative hm K)).
    exact: (@radon_compact_finite R S mu hr K compact_K).
  by have h := measure_nonnegative hm K; rewrite -(fineK finite) lee_fin in h.
have nonnegative_C : 0 <= C.
  rewrite /C; apply: addr_ge0; last exact: mulr_ge0 M0_0 (K_0 neg measure_neg radon_neg).
  apply: addr_ge0; last exact: mulr_ge0 M0_0 (K_0 pos measure_pos radon_pos).
  apply: addr_ge0; last exact: mulr_ge0 M1_0 (K_0 mass measure_mass radon_mass).
  exact: mulr_ge0 (addr_ge0 M1_0 (mulr_ge0 (ler0n R k) M0_0)) (K_0 mass measure_mass radon_mass).
pose error := (radon_value mass scale - radon_value normal derivative) -
  (radon_value pos theta - radon_value neg theta).
have error_bound r : 0 < r -> r <= 1 -> `|error| <= r*C.
  move=> r_pos r_le_one.
  pose f := allard_flattened_radial_profile theta chi r.
  pose d := allard_flattened_radial_profile_derivative theta derivative chi dchi r.
  pose q t := t * d t + k%:R * f t.
  have smooth_f := @allard_radial_flattened_class R theta chi r smooth_theta smooth_chi.
  have differential_f := @allard_radial_flattened_differential R theta derivative chi dchi r
    differential_theta differential_chi.
  have plateau t : 0 <= t < r -> f t = f 0.
    move=> /andP [nonnegative_t small_t].
    have hf := @allard_flattened_radial_profile_plateau R theta chi r r_pos
      (fun x hx => plateau_chi x (ltW hx)).
    have small0 : `|(0 : R)| < r by rewrite normr0.
    have f0 : f 0 = theta 0 := hf 0 small0.
    rewrite f0; apply: hf.
    by rewrite ger0_norm.
  have flatten_off t : ~ K t -> f t = 0 /\ d t = 0.
    move=> outside; have [zero_f [zero_d far]] := off_K t outside.
    have scaled_far : 2 <= `|t/r|.
      rewrite normrM normfV (ger0_norm (ltW r_pos)) ler_pdivlMr //.
      have h := ler_wpM2l (ler0n R 2) r_le_one.
      by rewrite mulr1 in h; exact: le_trans h (ltW far).
    have [hchi hdchi] := off_chi _ scaled_far.
    rewrite /f /d /allard_flattened_radial_profile /allard_flattened_radial_profile_derivative
      /chi hchi hdchi zero_f zero_d.
    split; ring.
  have compact_f : KC f.
    split.
    - exact: allard_radial_scalar_class_zero_continuous (norm_class_continuous (smooth_f 0%N)).
    - exact: real_function_compact_support_in_closed_set compact_K closed_K
        (fun t ht => (flatten_off t ht).1).
  have compact_d : KC d.
    split; first exact: allard_radial_scalar_derivative_regular smooth_f differential_f.
    exact: real_function_compact_support_in_closed_set compact_K closed_K
      (fun t ht => (flatten_off t ht).2).
  have compact_q : KC q := compact_radial_scale compact_f compact_d.
  have h_identity := identity f d r r_pos plateau smooth_f differential_f compact_f compact_d compact_q.
  have increment t : `|theta t-theta 0| <= M * `|t|.
    by have h := lipschitz_theta t 0; rewrite subr0 in h.
  have bounds t : `|f t-theta t| <= r*M0 /\ `|t*(d t-derivative t)| <= r*M1.
    have [bf bd] := @allard_radial_profile_flattening_errors R theta derivative chi dchi r M D
      r_pos (ltW positive_M) (ltW positive_D) bound_chi bound_dchi off_chi increment bound_derivative t.
    have factor x : (2*r)*x = r*(2*x) by ring.
    split.
    - rewrite /M0 -(factor M); exact: bf.
    - rewrite /M1 -(factor ((2*D+1)*M)); exact: bd.
  pose ef t := f t-theta t.
  pose ed t := d t-derivative t.
  pose eq_ t := q t-scale t.
  have subKc g h : KC g -> KC h -> KC (fun t => g t-h t).
    move=> hg hh.
    have -> : (fun t => g t-h t) = (fun t => g t+(-1 : R)*h t).
      by apply: funext=> t; rewrite mulN1r.
    exact: (function_lattice_add (@compactly_supported_continuous_functions_lattice R S)
      hg (compactly_supported_real_scale (-1) hh)).
  have mass_err : `|radon_value mass q-radon_value mass scale| <=
      (r*(M1+k%:R*M0))*fine (mass K).
    rewrite -radon_value_sub //.
    apply: (@allard_radon_compact_value_bound R S mass K eq_ _ measure_mass radon_mass compact_K
      (subKc _ _ compact_q compact_scale)).
    - exact: (mulr_ge0 (ltW r_pos) (addr_ge0 M1_0 (mulr_ge0 (ler0n R k) M0_0))).
    - move=> t.
      have -> : eq_ t = t*ed t+k%:R*ef t by rewrite /eq_ /ed /ef /q /scale; ring.
      apply: le_trans (ler_normD _ _) _.
      rewrite (normrM (k%:R : R) (ef t)) (ger0_norm (ler0n R k)).
      have -> : r*(M1+k%:R*M0) = r*M1+k%:R*(r*M0) by ring.
      exact: lerD (bounds t).2 (ler_wpM2l (ler0n R k) (bounds t).1).
    - move=> t ht; have [zf [zd _]] := off_K t ht; have [zf' zd'] := flatten_off t ht.
      by rewrite /eq_ /q /scale zf zd zf' zd' !mulr0 !addr0 subrr.
  have normal_err : `|radon_value normal d-radon_value normal derivative| <= (r*M1)*fine (mass K).
    rewrite -radon_value_sub //.
    apply: (@allard_radial_normal_value_error R n k V K ed (r*M1) is_V compact_K
      (subKc _ _ compact_d compact_derivative) (mulr_ge0 (ltW r_pos) M1_0) (fun t => (bounds t).2)).
    by move=> t ht; rewrite /ed (flatten_off t ht).2 (off_K t ht).2.1 subrr.
  have signed_err mu : is_measure mu -> is_radon_measure mu ->
      `|radon_value mu f-radon_value mu theta| <= (r*M0)*fine (mu K).
    move=> hm hr; rewrite -radon_value_sub //.
    apply: (@allard_radon_compact_value_bound R S mu K ef (r*M0) hm hr compact_K
      (subKc _ _ compact_f compact_theta) (mulr_ge0 (ltW r_pos) M0_0) (fun t => (bounds t).1)).
    by move=> t ht; rewrite /ef (flatten_off t ht).1 (off_K t ht).1 subrr.
  have triangle (a b : R) : `|a-b| <= `|a| + `|b|.
    by have h := ler_normD a (-b); rewrite normrN in h.
  have err_decomp : -error =
      ((radon_value mass q-radon_value mass scale)-(radon_value normal d-radon_value normal derivative)) -
      ((radon_value pos f-radon_value pos theta)-(radon_value neg f-radon_value neg theta)).
    change (radon_value mass q - radon_value normal d = radon_value pos f - radon_value neg f) in h_identity.
    rewrite /error; lra.
  rewrite -normrN err_decomp.
  apply: le_trans (triangle _ _) _.
  apply: le_trans (lerD (triangle _ _) (triangle _ _)) _.
  apply: le_trans (lerD (lerD mass_err normal_err)
    (lerD (signed_err pos measure_pos radon_pos) (signed_err neg measure_neg radon_neg))) _.
  have sumE : (r*(M1+k%:R*M0))*fine (mass K) + (r*M1)*fine (mass K) +
      ((r*M0)*fine (pos K)+(r*M0)*fine (neg K)) = r*C by rewrite /C; ring.
  by rewrite sumE.
have error_zero : error = 0.
  case: (eqVneq error 0)=> // different; exfalso.
  have positive_error : 0 < `|error| by rewrite normr_gt0.
  pose r := Num.min 1 (`|error|/(C+1))/2.
  have positive_C1 : 0 < C+1 by lra.
  have positive_r : 0 < r by rewrite /r divr_gt0 ?ltr0n // lt_min ltr01 divr_gt0.
  have r_le_one : r <= 1.
    rewrite /r ler_pdivrMr ?ltr0n // mul1r.
    by apply: le_trans _ (ler1n R 2); rewrite ge_min lexx.
  have small : r*(C+1) <= `|error|/2.
    rewrite /r (mulrAC _ _ (C+1)); apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
    have h : Num.min 1 (`|error|/(C+1)) <= `|error|/(C+1) by rewrite ge_min lexx orbT.
    apply: le_trans (ler_wpM2r (ltW positive_C1) h) _.
    by rewrite divfK ?gt_eqF.
  have bound := error_bound r positive_r r_le_one.
  have rC : r*C <= r*(C+1).
    have wider : C <= C+1 by rewrite lerDl ler01.
    exact: (ler_wpM2l (ltW positive_r) wider).
  have half_strict : `|error|/2 < `|error|.
    rewrite ltr_pdivrMr ?ltr0n //.
    have h : `|error|*1 < `|error|*2 by rewrite (ltr_pM2l positive_error) ltr1n.
    by rewrite mulr1 in h.
  by move: (lt_le_trans half_strict (le_trans bound (le_trans rC small))); rewrite ltxx.
apply/eqP; rewrite -subr_eq0.
exact/eqP.
Qed.

End RadialGeneralProfile.
