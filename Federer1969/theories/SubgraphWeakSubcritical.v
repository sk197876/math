(** Federer (1969), 4.5.15, pp. 510–511. Apply the smooth
    sharp bound to the regularisations of 4.5.9, p. 488.
    The smoothed boundary has the original weak gradient
    as its convolution density and bounds the Lp norms of
    the differentials uniformly. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  InnerOwnNormTopology HomeomorphismUP
  ExteriorGrading FiniteCoordinates EuclideanOneCoordinate EuclideanRectangularAdjoint
  EuclideanLebesgueDimensions EuclideanBallVolume
  NormRegularity NormClassOneUP ScalarEuclideanDifferentialTarget
  ContinuousCompactFieldIntegral MeasurableRealNormed MeasurableNormedFunctionUP
  ExtendedLatticeDensity ExtendedRealOrderTopology
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureSubsetIntegral
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension SummableRealFunctionUP SummableRealNormed
  RealPower RealPowerContinuity TotalScalarLpUP RadialHolderExtensionPolar
  CurrentSpaces CurrentBoundary CurrentCoefficientNorms CurrentOpenDensityActionUP
  SmoothCompactSet NormalTopCoefficient SubgraphCurrentHead SubgraphCurrentStatement
  SubgraphMorreyScalarTarget SubgraphMorreyRegularizationSequence
  SubgraphSmoothLone SubgraphSmoothSubcritical SubgraphSobolevLonePassage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphWeakSubcritical.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable k : nat.
Local Notation n := (k.+2).
Local Notation X j := (R_n R j).
Local Notation h j := (@euclidean_inner_productP R j).
Local Notation N j := (inner_norm (h j)).
Local Notation hN j := (inner_norm_real_norm (h j)).
Local Notation XT j := (real_norm_metric_space (hN j)).
Local Notation IT j := (inner_metric_space (h j)).
Local Notation Full := (@setT (X n)).
Local Notation hB := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n Full hB n).
Local Notation bd := (@current_boundary R h2 n k.+1 Full hB).
Local Notation V := (exterior_power (X n) k.+1).
Local Notation VN := (@current_vector_mass R h2 n k.+1).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation alpha := (@euclidean_unit_ball_volume R n).
Local Notation d := (n%:R:R).
Local Notation e := (@euclidean_one_embed R).
Local Notation s := (@euclidean_one_project R).
Local Notation beta := (d/(d-1)).
Local Notation c := ((d * real_power alpha d^-1)^-1).
Local Notation hIHB := (@inner_own_norm_homeomorphism R (X n) _ (h n)).
Local Notation coeff p := (real_power alpha (-d^-1) * p * (d-1) / (d * (d-p))).
Local Notation eta p := (d * p / (d - p)).

Local Lemma subgraph_subcritical_coefficient_at_one : coeff 1 = c.
Proof.
have hd1 : 0<d-1 by rewrite subr_gt0; change ((1%:R:R)<n%:R); rewrite ltr_nat.
have hAlpha : 0<alpha := (@euclidean_unit_ball_volumeE R n).2.
have hN0 : d-1 != 0 by rewrite (gt_eqF hd1).
have eRatio : (d-1)/(d*(d-1)) = d^-1.
  by rewrite invfM mulrCA mulfV ?mulr1.
by rewrite mulr1 -mulrA eRatio invfM
  (@real_power_negative_exponent R alpha d^-1 hAlpha) mulrC.
Qed.

(** Source for [federer_4_5_15_subcritical]: the sharp
    inequality for a compactly supported function with
    weak-gradient boundary density in Federer 4.5.15, p. 510. *)
Theorem federer_4_5_15_subcritical (K : smooth_compact_set (hN n) Full)
    (T : C) (f : X n -> R) (w : X n -> V) (p D : R) :
  1<=p -> p<d ->
  (forall x, ~smooth_compact_carrier K x -> f x=0) ->
  @subgraph_current_hypotheses R h2 n T f ->
  @is_open_current_density_action R h2 n k.+1 Full hB Leb w (bd T) ->
  is_measure_summable Leb (real_total_integrand (fun x => VN (w x))) ->
  is_measure_integral Leb (real_total_integrand (fun x => real_power (VN (w x)) p)) D%:E ->
  exists I : R, 0<=I /\
    is_measure_integral Leb (real_total_integrand (fun x => real_power `|f x| (eta p))) I%:E /\
    real_power I (eta p)^-1 <= coeff p * real_power D p^-1.
Proof.
move=> hp hpn hOff hT hBdr hL1 hD.
have [K' [u [L [J [hUi hErr]]]]] := @subgraph_morrey_regularization_sequence R h2 k.+1 K T f w p D
  hp hOff hT hBdr hL1 hD.
pose K0 := smooth_compact_carrier K `|` smooth_compact_carrier K'.
have hKr (M : smooth_compact_set (hN n) Full) : @compact (IT n) (smooth_compact_carrier M).
  have h := continuous_compact (continuous_subspaceT (homeomorphism_inverse_continuous hIHB))
    (smooth_compact_is_compact M).
  by rewrite image_id in h.
have hK0 : @compact (IT n) K0 := compactU (hKr K) (hKr K').
have [a [ha ha0]] := @hErr K0 hK0.
have hAi i : is_measure_integral Leb (real_total_integrand (fun x => `|u i x-f x|)) (a i)%:E.
  apply: (measure_integral_graph_equivalent _ (ha i))=> x z.
  case: (pselect (K0 x))=> hx.
  - exact: (@partial_function_zero_extension_on (X n) (extended_real_line R) 0%E K0
      (real_total_integrand (fun x => `|u i x-f x|)) x z hx).
  - have h1 : ~smooth_compact_carrier K x by move=> h; apply: hx; left.
    have h2' : ~smooth_compact_carrier K' x by move=> h; apply: hx; right.
    rewrite partial_function_zero_extension_graph !real_total_integrand_graph
      (hOff x h1) ((hUi i).2.2.1 x h2') subrr normr0.
    split.
    * by move=> [[hOut _]|[_ e']]; [case: hx|symmetry].
    * by move=> e'; right; split; [exact hx|symmetry].
have hUn i : is_measurable_normed_function Leb (total_scalar_function (u i)).
  exact: (@continuous_euclidean_field_measurable_normed R n R^o (fun x : R^o => `|x|)
    (@scalar_absolute_value_norm R) (u i) (norm_class_continuous ((hUi i).1 0%N))).
have [hfM _ _] := hT.
have hFM : is_measurable_normed_function Leb (total_scalar_function f).
  apply: (@measurable_real_function_in_normed_space R (XT n) Leb hLeb).
  exact: (real_integrand_measurable_scalar_norm hLeb hfM).
have hp0 : 0<p := lt_le_trans ltr01 hp.
have hnd : 0<d-p by rewrite subr_gt0.
have hd0 : 0<d by rewrite ltr0n.
have hd1 : 0<d-1 by rewrite subr_gt0; change ((1%:R:R)<n%:R); rewrite ltr_nat.
have he : 0<eta p by rewrite divr_gt0 // mulr_gt0.
have hC : 0<=coeff p by rewrite divr_ge0 ?mulr_ge0 ?real_power_nonnegative ?ltW.
have hBound : 0 <= coeff p * real_power D p^-1 by rewrite mulr_ge0 ?real_power_nonnegative.
have hEach i : exists I : R, 0<=I /\
    is_measure_integral Leb (real_total_integrand (fun x => real_power `|u i x| (eta p))) I%:E /\
    real_power I (eta p)^-1 <= coeff p * real_power D p^-1.
  have [hU [hL [hOff' [hPow hJ]]]] := hUi i.
  have [hFs hFL] := @subgraph_morrey_scalar_target_regular R (X n) (N n) (hN n) Full (u i) (L i) hU hL.
  pose F x := e (u i x).
  pose DF x := @scalar_euclidean_target_hom R (X n) (L i x).
  have hF0 x : ~smooth_compact_carrier K' x -> F x=0.
    move=> hx; rewrite /F (hOff' x hx); by apply/ffunP=> j; rewrite /euclidean_one_embed !ffunE.
  have hPow' : is_measure_integral Leb (real_total_integrand (fun x =>
      real_power (N n (euclidean_rectangular_adjoint (DF x) (@coordinate_basis R 1 ord0))) p)) (J i)%:E.
    by apply: (measure_integral_graph_equivalent _ hPow)=> x y;
      rewrite !real_total_integrand_graph /DF subgraph_morrey_scalar_target_gradient.
  have hJD : real_power (J i) p^-1 <= real_power D p^-1.
    have hpi : 0 < p^-1 by rewrite invr_gt0.
    move: hJ=> /andP [h0 h1]; exact: real_power_monotone h0 h1 hpi.
  suffices [I [hI0 [hI hLe]]] : exists I : R, 0<=I /\
      is_measure_integral Leb (real_total_integrand (fun x => real_power `|u i x| (eta p))) I%:E /\
      real_power I (eta p)^-1 <= coeff p * real_power (J i) p^-1.
    exists I; split=> //; split=> //; exact: le_trans hLe (ler_wpM2l hC hJD).
  case: (eqVneq p 1)=> [eP|hp1].
  - have hPow1 : is_measure_integral Leb (real_total_integrand
        (fun x => N n (euclidean_rectangular_adjoint (DF x) (@coordinate_basis R 1 ord0)))) (J i)%:E.
      apply: (measure_integral_graph_equivalent _ hPow')=> x y.
      by rewrite !real_total_integrand_graph eP real_power_one_exponent ?inner_norm_nonnegative.
    have [I [hI0 [hI hLe]]] := @federer_4_5_15_smooth_lone R k K' F DF (J i) (hFs n) hFL hF0 hPow1.
    exists I; split=> //; split.
    + by apply: (measure_integral_graph_equivalent _ hI)=> x y;
        rewrite !real_total_integrand_graph /F euclidean_one_embedK eP mulr1.
    + move: hJ=> /andP [h0 _].
      by rewrite eP mulr1 invr1 real_power_one_exponent // subgraph_subcritical_coefficient_at_one.
  - have hp' : 1<p by rewrite lt_neqAle eq_sym hp1 hp.
    have [I [hI0 [hI hLe]]] := @federer_4_5_15_smooth_subcritical R k p hp' hpn F DF
      (hFs n) hFL K' hF0 (J i) hPow'.
    exists I; split=> //; split=> //.
    by apply: (measure_integral_graph_equivalent _ hI)=> x y;
      rewrite !real_total_integrand_graph /F euclidean_one_embedK.
have [I hJ] := choice hEach.
exact: (@subgraph_sobolev_lone_passage R (XT n) Leb hLeb u f a I (eta p)
  (coeff p * real_power D p^-1) he hBound hUn hFM hAi ha0 hJ).
Qed.
End SubgraphWeakSubcritical.
