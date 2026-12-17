(** Federer (1969), 4.3.5, p. 442: compact smooth tests approach the
    two ball forms, and their separated product is a compact smooth
    test on the product target. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanNormClosedBalls EuclideanBlockLinearMaps
  NormRegularity NormClassZeroTopology ScalarNormExtendedEmbedding
  RealMetricBackground BaireFunctions ClosedCharacteristicBaire
  CharacteristicFunctionUP
  MetricClosedBalls AlternatingZero CurrentSpaces CurrentConstantFields
  CurrentCoefficientNorms SmoothCompactSet SmoothCompactCutoffUP
  CurrentCompactShrinkingScalarTests CurrentScalarCutoffFormTest
  CurrentCartesianDomain EuclideanCartesianMap CurrentCartesianTestProductUP
  CurrentCartesianTestProductSealed CurrentOpenRestriction MapSliceBallForm
  SlicePropertiesIntegral SliceIteratedProductForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceIteratedCutoffForms.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation X d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hN d)).
Local Notation Ball d := (@metric_closed_ball R [the metricType R of M d]).
Local Notation Full d := (fun _ : X d => True).
Local Notation hFull d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (N d) x).
Local Notation D d := (@current_test_space R h2 d (Full d) (hFull d) d).
Local Notation tv d := (@current_test_value R h2 d (Full d) (hFull d) d).

(** Source for [slice_iterated_ball_indicator]: the scalar
    characteristic of B(y,rho) in eta_{y,rho} and zeta_{z,sigma},
    Federer 4.3.5, p. 442. *)
Definition slice_iterated_ball_indicator d (y : X d) (r : R) (x : X d) :
    R :=
  if pselect (Ball d y r x) then 1 else 0.

(** Source for [slice_iterated_ball_formE]: the closed-ball volume
    form in the printed eta_{y,rho} is the indicator times the
    original coordinate volume, Federer 4.3.5, p. 442. *)
Lemma slice_iterated_ball_formE d (y : X d) (r : R) :
  map_slice_ball_form h2 y r =
  slice_scalar_volume_form h2 (slice_iterated_ball_indicator y r).
Proof.
apply: funext=> x.
rewrite /map_slice_ball_form /slice_scalar_volume_form
  /slice_iterated_ball_indicator.
by case: (pselect (Ball d y r x))=> hx; rewrite ?scale1r ?scale0r.
Qed.

(** Source for [slice_iterated_ball_indicator_baire]: the scalar
    ball factor in the bounded Baire forms of Federer 4.3.5,
    p. 442, by 2.2.15, p. 70. *)
Lemma slice_iterated_ball_indicator_baire d (y : X d) (r : R) :
  is_slice_bounded_baire_function (slice_iterated_ball_indicator y r).
Proof.
pose B := @metric_closed_ball R [the metricType R of M d] y r.
pose u := fun x : M d => (slice_iterated_ball_indicator y r x : real_line_metric R).
have hU : is_characteristic_function B u.
  by constructor=> x hx; rewrite /u /slice_iterated_ball_indicator; case: pselect.
split.
  exact: (closed_characteristic_baire (@metric_closed_ball_closed R
    [the metricType R of M d] y r) hU).
exists 1; split; first exact: ler01.
by move=> x; rewrite /slice_iterated_ball_indicator; case: (pselect (Ball d y r x))=> hx;
  rewrite ?normr1 ?normr0 ?lexx.
Qed.

(** Source for [slice_iterated_compact_ball_form_approximation]: the
    approximation of the closed-ball forms by compact smooth forms
    invoked in Federer 4.3.5, p. 442. The scalar cutoffs lie in [0,1],
    and at each fixed point they eventually equal the ball indicator. *)
Lemma slice_iterated_compact_ball_form_approximation d (y : X d) (r : R) :
  exists (u : nat -> X d -> R) (eta : nat -> D d),
    (forall i x, 0 <= u i x <= 1) /\
    (forall i, is_slice_bounded_baire_function (u i)) /\
    (forall x, exists I, forall i, (I <= i)%N ->
      u i x = slice_iterated_ball_indicator y r x) /\
    forall i, tv d (eta i) = slice_scalar_volume_form h2 (u i).
Proof.
pose B := @metric_closed_ball R [the metricType R of M d] y r.
pose K := @Build_smooth_compact_set R (X d) (N d) (hN d) (Full d)
  B (fun _ _ => Logic.I) (@euclidean_norm_closed_ball_compact R d y r).
have [u [gamma [hGamma [hRange [hOff hVal]]]]] :=
  @current_compact_shrinking_scalar_tests_exists R h2 d
    (Full d) (hFull d) K.
pose omega := @current_constant_form R h2 d (Full d) (hFull d) d
  (map_slice_volume_form h2 d).
pose eta i := @current_scalar_cutoff_form_test R h2 d d (Full d)
  (hFull d) omega (gamma i).
exists u, eta; split; first exact: hRange.
split.
  move=> i; split.
    apply: continuous_baire_function.
    move=> x.
    have hC := @norm_class_zero_continuous_at R (X d) R^o (N d)
      (fun t : R^o => `|t|) (hN d) (@scalar_absolute_value_norm R) (Full d) (u i) x
      (norm_class_continuous (smooth_cutoff_class (hGamma i) 0%N)) Logic.I.
    exact: (continuous_comp hC (@scalar_norm_real_identity_continuous R (u i x))).
  exists 1; split; first exact: ler01.
  move=> x; have /andP [hx0 hx1] := hRange i x.
  by rewrite ger0_norm.
split.
  move=> x; rewrite /slice_iterated_ball_indicator.
  case: (pselect (Ball d y r x))=> hx; last exact: hOff x hx.
  exists 0%N=> i _.
  have [V [_ [hBV hV]]] := smooth_cutoff_neighbourhood_plateau (hGamma i).
  exact: hV x (hBV x hx).
move=> i; apply: funext=> x.
rewrite /eta current_scalar_cutoff_form_test_values //.
by rewrite hVal // zero_formK /omega current_constant_form_values.
Qed.

(** Source for [slice_iterated_test_product]: the compact test on the
    whole product space representing the wedge of the two compact
    target tests in Federer 4.3.5, p. 442. It is the original
    separated test of 4.1.8, p. 360, with its domain written as the
    whole concatenated Euclidean space. *)
Lemma slice_iterated_test_product n v (eta : D n) (zeta : D v) :
  exists omega : D (n + v),
    tv (n + v) omega = slice_iterated_block_form h2 (tv n eta) (tv v zeta).
Proof.
pose AB := @euclidean_cartesian_set R n v (Full n) (Full v).
pose hAB := @current_cartesian_domain_open R n v (Full n) (Full v)
  (hFull n) (hFull v).
pose alpha := @CartesianTestProduct.value R h2 n v (Full n) (Full v)
  (hFull n) (hFull v) n v eta zeta.
pose hIncl := fun (x : X (n + v)) (_ : AB x) => Logic.I.
exists (@current_open_test_extension R h2 (n + v) (n + v)
  AB (Full (n + v)) hAB (hFull (n + v)) hIncl alpha).
have hVal := (@CartesianTestProduct.laws R h2 n v (Full n) (Full v)
  (hFull n) (hFull v) n v).2.
apply: funext=> x.
rewrite current_open_test_extension_values.
have hx : AB x by split.
by rewrite /alpha (hVal eta zeta x hx).
Qed.

End SliceIteratedCutoffForms.
