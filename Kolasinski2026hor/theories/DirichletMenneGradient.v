(** MK2, Lemma 6.11, p. 18, (4). Represent the signed test
    functional by a conjugate gradient field and apply the
    unit-ball estimate of Menne (2013), Theorem 3.2. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP HilbertFormCompactness
  RealNormUP NormMetric Hom SymmetricForms SymmetricOperatorNorm CurrentMapDifferential EllipticSystemForms
  LinearBasis FiniteDualDimension OrthonormalFamilies SubspaceCarrier TotalMeasurableFunctionSpace MeasureLpNormTotal
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureIntegralGraphEquivalence SummableRealFunctionUP
  PartialFunctionBasic MeasurableFunctionUP MeasurableTotalBasic TopologicalBorel BorelFunctionUP BorelFunctionBasic RealMetricBackground NormMetricScaleContinuity InnerNormTopologyAdapters TotalScalarLpUP TotalScalarLpFiniteSeminorm
  ConjugateExponents ExtendedRealOrderLimit EllipticL2.
From Menne2013 Require Import GradientRepresentation UnitBallNearIdentityEstimate.
From MK2 Require Import Ellipticity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletMenneGradient.
Variables (R : realType) (n k : nat) (Tests : lmodType R).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation HN := (real_norm_metric_space GH).
Local Notation op := (symmetric_operator_norm GH.1 (fun t : R^o => `|t|)).
Local Notation RT := (real_line_metric R).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation b0 := (@mk2_6_5_laplacian_form R m k).
Local Notation B := [set x : E | `|x|<1].
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation mu := (measure_restrict Leb B).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) B).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : E -> HT))).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation D phi := (@current_map_differential R m k B phi).
Local Notation len f := (fun x : X => NH (f x)).
Local Notation L t := (total_scalar_lp mu t%:E).
Local Notation N t := (finite_total_scalar_lp_norm mu t%:E).
Local Notation FM := (GRing.Lmodule.clone R (E -> HN) _).
Local Notation hSub := (@total_measurable_normed_subspace R E H NH GH mu hm).
Local Notation Gen := (subspace_space hSub).
Local Notation value := (@subspace_val R FM hSub).
Local Notation Norm t := (@total_measurable_lp_norm R E H NH GH mu hm t).
Variables (d : nat) (e : 'I_d -> H).
Hypotheses (he : orthonormal_family dot e) (hBasis : is_basis e).

Theorem mk2_6_11_gradient_estimate_from_signed_test_functional p : 2 <= p ->
  exists eps C, 0 < eps <= 1/2 /\ 0 < C /\
  forall (a : X -> A) (F : X -> H) b (phi : nat -> X -> Y) (b_j : nat -> R)
    (G : Hom Tests Gen) (S : Hom Tests R^o) (K : R),
    (forall x, B x -> (op (b0-a x)%R <= eps%:E)%E) ->
    (forall v w, is_borel_function (fun x : E => (elliptic_form_value (a x) v w : RT))) ->
    M F -> I (fun x => (len F x)^+2) b -> L p (len F) ->
    (forall j, is_elliptic_system_test B (phi j)) ->
    (forall j, M (fun x => D (phi j) x-F x) /\ I (fun x => (NH (D (phi j) x-F x))^+2) (b_j j)) ->
    extended_order_limit (fun j => (b_j j)%:E) 0 ->
    0 <= K ->
    (forall theta i, L (finite_conjugate_exponent p) (fun x => dual_basis hBasis i (value (G theta) x))) ->
    (forall theta, ((`|S theta|)%:E <= K%:E * Norm (finite_conjugate_exponent p) (G theta))%E) ->
    (forall theta, is_elliptic_system_test B theta -> exists psi : Tests,
      measure_almost_everywhere mu [set x | value (G psi) x=D theta x] /\
      I (fun x => elliptic_form_value (a x) (F x) (D theta x)) (-S psi)) ->
    N p (len F) <= C*K.
Proof.
move=> hp.
have [eps [C [heps [hC hEst]]]] := @menne_3_2_unit_ball_gradient_apriori R n k p hp.
have eB : [set x : E | inner_norm hX (x-(0:E)) < 1] = B.
  by apply/seteqP; split=> x; rewrite /= subr0 inner_norm_topologyE.
rewrite eB in hEst.
exists eps,C; split=> //; split=> //.
move=> a F b phi b_j G S K hNear hBorel hF hMoment hLp hPhi hErr hLim hK hCoord hBound hMatch.
have hp1 : 1 < p := lt_le_trans (ltr1n R 2) hp.
pose s := finite_conjugate_exponent p.
have hs := finite_conjugate_exponent_strict hp1.
have hConj : finite_conjugate_exponent s=p.
  have hp0 : 0 < p-1 by rewrite subr_gt0.
  rewrite /s /finite_conjugate_exponent.
  have e0 : p/(p-1)-1=(p-1)^-1 by field; rewrite gt_eqF.
  by rewrite e0 invrK divfK ?gt_eqF.
have [g [hM [_ [hL [hG hE]]]]] := @menne_3_2_represent_test_gradient_field R E H Tests mu hm dot hH d e he hBasis
  s K G S hs hK hCoord hBound.
rewrite hConj in hL hG.
have hMeas : M g.
  apply: (@measurable_total_borel_postcomposition R E HN HT mu hm g (fun z : HN => (z : HT)) hM).
  apply: continuous_borel_function.
  apply: (@metric_fixed_lipschitz_continuous R HN HT _ 1 ler01)=> u v.
  by rewrite inner_metric_distanceE mul1r.
have hEq theta : is_elliptic_system_test B theta -> exists c : R,
  I (fun x => elliptic_form_value (a x) (F x) (D theta x)) c /\ I (fun x => dot (g x) (D theta x)) c.
  move=> ht.
  have [psi [heq hEq]] := hMatch theta ht.
  exists (-S psi); split=> //.
  apply: (@measure_integral_almost_equal R E mu hm _ _ _ (hE psi)).
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ heq)=> x hx.
  have ex : value (G psi) x=D theta x := hx.
  exists ((dot (g x) (D theta x))%:E).
  by rewrite !real_total_integrand_graph ex (inner_symmetric hH (D theta x) (g x)).
have hGrad := @hEst b0 a F g b phi b_j (@mk2_6_5_laplacian_form_value R m k)
  hNear hBorel hF hMoment hMeas hLp hL hEq hPhi hErr hLim.
have hNG : N p (len g) <= K.
  by move: hG; rewrite -(@finite_total_scalar_lp_norm_exact R E mu hm p%:E _ hL) lee_fin.
exact: le_trans hGrad (ler_wpM2l (ltW hC) hNG).
Qed.
End DirichletMenneGradient.
