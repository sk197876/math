(** Kolasiński, Lemma 9.18. A canonical sheet point lies in
    the cylinder and has positive weight density. Its slope
    lies in the region where the modified integrand agrees
    with area, so it has the required area differential. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts TensorUP Hom Bilinear
  InnerMetric InnerNorm EuclideanHomOperator EuclideanRectangularAdjoint NormDifferentialUP
  MeasureUP MeasureBasic MeasureAlmostBasic MeasureSupport MeasureSupportLaws PositiveMetricDensityCarrier
  MetricDensities MetricDensityZero MetricOpenShrinking MetricClosedBalls CoveringFamilyUP PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds.
From Menne2010 Require Import MultiplePoints ApproximationStatement.
From Menne2012 Require Import Approximation315Function.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry DecaySheetCarrier
  DecaySheetCanonicalCarrier AreaIntegrand DecaySheetFluxSum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCanonicalSheetFluxGeometry.
Variables (R : realType) (k l Q : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation GA := (projection_grassmann R n k).
Local Notation H := (Hom (E k) (E l)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation area := (@mk2_7_2_area_integrand R k l).
Local Notation abs := (fun x : R^o => `|x|).
Variables (T : GA) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (mu : set (X n) -> \bar R) (A : set (X n)).
Local Notation X0 := (mk2_8_2_X mu p A Q).
Local Notation f := (@menne_3_15_f R k l mu p q A Q).
Variables (r eta : R) (dPhi dG : H -> Hom H R^o).

Theorem mk2_9_18_canonical_sheet_flux_point (x : X k) (y : X l) (D : H) :
  (0 < k)%N -> (0 < Q)%N -> mk2_8_2_projections T p q -> is_measure mu ->
  A `<=` menne_cylinder T (0:X n) r r%:E -> mk2_8_2_f_requirement mu p q A f ->
  (forall z, measure_support mu z -> N n z < 4*r -> N l (q z) <= N n z/4) ->
  (forall F, has_norm_differential NH abs setT area F (dPhi F)) ->
  (forall F, NH F <= eta -> dPhi F=dG F) ->
  X0 x -> menne_qpoint_support (f x) y -> euclidean_operator_norm D <= eta/(Num.sqrt k%:R) ->
  let z := (j x+i y : X n) in
  mk2_closed_cylinder T 0 r r z /\ (N n z < 4*r -> N l (q z) <= N n z/4) /\
    has_norm_differential NH abs setT area D (dG D).
Proof.
move=> dim Q0 frame measure_mu in_cylinder fits cone actual agreement Xx atom slope z.
have carrier : @mk2_9_15_sheet_carrier R k l Q p q X0 f z.
  by exists x,y; split=> //; split.
have [Az [_ [a [density a0]]]] := (@mk2_9_15_canonical_sheet_carrier R k l Q mu T p q A r r%:E
  frame Q0 in_cylinder fits z).1 carrier.
have support_z : measure_support mu z.
  apply: (@measure_support_positive_neighborhood R (X n) mu measure_mu _ (measure_support_specification mu) z).2.
  move=> U Uopen Uz.
  case: (eqVneq (mu U) 0%E)=> [null_U|positive].
  2: by rewrite lt_neqAle eq_sym positive (measure_nonnegative measure_mu).
  exfalso.
  have [d [d0 closed_in_U]] := metric_open_contains_closed_ball Uopen Uz.
  have upper_zero : upper_metric_density k mu z=0%E.
    apply: (@metric_upper_density_zero_iff_small R (X n) k mu z measure_mu).2=> e e0.
    exists d; split=> // t /andP[t0 td].
    have null_ball : mu (metric_closed_ball z t)=0%E.
      apply: (measure_null_subset measure_mu _ null_U)=> w near_w.
      exact: closed_in_U w (le_trans near_w (ltW td)).
    by rewrite /metric_ball_density null_ball mul0e lee_fin; exact: ltW e0.
  have a_zero : a=0%E := etrans (esym density.1) upper_zero.
  by move: a0; rewrite a_zero ltxx.
have [base normal] := in_cylinder z Az.
split.
  split; first exact base.
  change (N n ((hom_of_linear (linear_id (E n))-set_val T) (z-0)) <= r).
  by rewrite (linB (hom_eval_linear _)) hom_of_linearE; move: normal; rewrite lee_fin.
split; first exact: cone z support_z.
exact: (@mk2_9_18_area_differential_of_operator_slope R k l dPhi dG eta D dim actual agreement slope).
Qed.

End DecayCanonicalSheetFluxGeometry.
