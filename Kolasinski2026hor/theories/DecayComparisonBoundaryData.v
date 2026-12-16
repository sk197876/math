(** Kolasiński, Lemma 9.23. The weak gradients of the fixed
    barycentre on different comparison balls agree almost
    everywhere. Use one representative in the Dirichlet
    comparison and the distributional action. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormDifferentialUP NormDifferentialDirectional
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  RestrictedAlmostEverywhere TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpAlmostEquality.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import VectorSobolevTrace EllipticOperators AreaDirichletAlmostAgreement
  DecayComparisonSobolevRestriction EnergyTestGradient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonBoundaryData.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R k).
Local Notation HP := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation NH := (inner_norm HP).
Local Notation T := (inner_metric_space IP).
Local Notation U r := [set x : T | NX (x-0) < r].
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu r := (measure_restrict Leb (U r)).
Local Notation N r f := (finite_total_scalar_lp_norm (mu r) (2:R)%:E f).
Local Notation W r := (@mk2_6_2_vector_w1p R m k (U r) (hU r) 2).
Local Notation Tr r := (@mk2_6_16_vector_w1p_zero_trace R m k (U r) (hU r) 2).
Local Notation Act r := (@mk2_6_2_L_action R m k (U r) (hU r) (U r)).
Local Notation error F G := (fun x : T => NH (F x-G x)).
Variables (r b : R) (u g : X -> Y) (F G Glarge : X -> H) (dG : H -> Hom H R^o).
Local Notation actual D := [set x : T | has_norm_differential NX NY setT g x (D x)].

Theorem mk2_9_23_common_barycentre_gradient :
  r <= b -> measure_almost_everywhere (mu r) (actual G) -> measure_almost_everywhere (mu b) (actual Glarge) ->
  measure_almost_everywhere (mu r) [set x : T | G x=Glarge x].
Proof.
move=> nested on_r on_b.
have measure_r := measure_restrict_is_measure measure_Leb (U r).
have on_r_large : measure_almost_everywhere (mu r) (actual Glarge).
  apply/(@restricted_almost_everywhere_iff R T Leb (U r) (actual Glarge)).
  have h := (@restricted_almost_everywhere_iff R T Leb (U b) (actual Glarge)).1 on_b.
  apply: (@measure_almost_everywhere_mono R T Leb measure_Leb _ _ _ h)=> x hx xr.
  exact: hx (lt_le_trans xr nested).
apply: (@measure_almost_everywhere_mono R T (mu r) measure_r _ _ _
  (measure_almost_everywhere_and measure_r on_r on_r_large))=> x [small large].
exact: (@norm_differential_unique R X Y NX NY (inner_norm_real_norm IP) (inner_norm_real_norm JP)
  setT g x (G x) (Glarge x) small large).
Qed.

Theorem mk2_9_23_reuse_barycentre_gradient :
  r <= b -> measure_almost_everywhere (mu r) (actual G) -> measure_almost_everywhere (mu b) (actual Glarge) ->
  W b g Glarge -> W r g G -> W r u F ->
  Tr r (fun x => u x-g x) (fun x => F x-G x) ->
  (forall z Dz, W r z Dz -> Act r dG Dz 0 -> N r (error F G) <= 3*N r (error G Dz)) ->
  Tr r (fun x => u x-g x) (fun x => F x-Glarge x) /\
  forall z Dz, W r z Dz -> Act r dG Dz 0 -> N r (error F Glarge) <= 3*N r (error Glarge Dz).
Proof.
move=> nested on_r on_b Wlarge Wg Wu trace compare.
have measure_r := measure_restrict_is_measure measure_Leb (U r).
have ae := mk2_9_23_common_barycentre_gradient nested on_r on_b.
have Gsmall := @mk2_9_23_comparison_sobolev_restriction R m k r b nested 2 g Glarge (ler1n R 2) Wlarge.
have diff_ae : measure_almost_everywhere (mu r) [set x : T | F x-G x=F x-Glarge x].
  by apply: (@measure_almost_everywhere_mono R T (mu r) measure_r _ _ _ ae)=> x /= ->.
split.
- apply: (@mk2_7_6_trace_representative_agreement R m k (U r) (hU r) 2 _ _ _ _ _ diff_ae trace).
  exact: (@measure_almost_everywhere_mono R T (mu r) measure_r _ _ _ (measure_almost_everywhere_true measure_r)).
move=> z Dz Wz stationary.
have norm_l2 f D w E : W r f D -> W r w E -> total_scalar_lp (mu r) (2:R)%:E (error D E).
  move=> Wf Ww.
  exact: (@mk2_6_16_hom_difference_l2 R m k (U r) D E Wf.2.1 Ww.2.1 Wf.2.2.2.1 Ww.2.2.2.1).
have equal f h : total_scalar_lp (mu r) (2:R)%:E f -> total_scalar_lp (mu r) (2:R)%:E h ->
    measure_almost_everywhere (mu r) [set x : T | f x=h x] -> N r f=N r h.
  rewrite /finite_total_scalar_lp_norm=> f2 h2 agreed.
  by rewrite (@total_scalar_lp_norm_almost_equal R T (mu r) measure_r (2:R)%:E f h f2 h2 agreed).
have left : N r (error F G) = N r (error F Glarge).
  apply: equal (norm_l2 _ _ _ _ Wu Wg) (norm_l2 _ _ _ _ Wu Gsmall) _.
  by apply: (@measure_almost_everywhere_mono R T (mu r) measure_r _ _ _ diff_ae)=> x /= ->.
have right : N r (error G Dz) = N r (error Glarge Dz).
  apply: equal (norm_l2 _ _ _ _ Wg Wz) (norm_l2 _ _ _ _ Gsmall Wz) _.
  by apply: (@measure_almost_everywhere_mono R T (mu r) measure_r _ _ _ ae)=> x /= ->.
by rewrite -left -right; exact: compare z Dz Wz stationary.
Qed.

End DecayComparisonBoundaryData.
