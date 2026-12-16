(** MK2, Lemma 6.11, p. 18, (4). The volume load is
    controlled by the gradient norm of the actual compact
    vector tests, by the zero-trace Poincare inequality. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanBallVolume InnerMetric InnerNorm InnerNormTopologyAdapters InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP FiniteCoordinates
  Distributions SmoothTestEvaluation SymmetricMultiIndices SymmetricMonomialTuples DistributionIteratedDerivative
  CurrentMapDifferential EllipticSystemForms EllipticWeakEquation EllipticTestExtension GradientKernelConvolution
  MeasureUP MeasureRestriction BorelRegularMeasureUP TopologicalBorel TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP
  TotalScalarLpNormLaws RealScalarOrderLimits RealPower.
From GT2001 Require Import SobolevSpaces WeakDerivative SobolevTraceGradientApproximation
  SobolevFirstOrderCoordinateTrace SobolevCompactTestLp SobolevCompactTestDerivative SobolevFamilyComplete SobolevGradientLength.
From MK2 Require Import WeakVectorTestCoordinates.
From MK2 Require Import DirichletGradientLength DirichletCoordinatePoincare DirichletLaplaceTransfer.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletCompactTestPoincare.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x) (hB : borel_set U).
Variables p mass : R.
Hypotheses (hmDim : (0 < m)%N) (hp : 1 < p) (hMass : 0 < mass) (hVol : Leb U=mass%:E).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation ST := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation sv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation SE := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation diff := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU SE ev hS DD hD).
Local Notation c i := (gt_one_coordinate_multiindex i).
Local Notation d i phi := (sv (diff (symmetric_monomial_tuple e (c i)) phi)).
Local Notation VT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation vv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation hV := (@distribution_smooth_laws R X Y NX NY GX GY U hU).
Local Notation D theta := (@current_map_differential R m k setT (vv theta)).
Local Notation rho := (real_power (mass/(euclidean_unit_ball_volume R m)) (m%:R)^-1).
Local Notation len theta := (fun x : X => NH (D theta x)).
Local Notation J := [the finType of ('I_m * 'I_k)%type].

Theorem mk2_6_11_compact_vector_test_poincare (theta : VT) :
  L (len theta) /\ (forall i j, L (fun x => D theta x (e i) j)) /\
  forall j, L (fun x => vv theta x j) /\ N (fun x => vv theta x j) <= rho * m%:R * N (len theta).
Proof.
have hUM := borel_regular_borel_measurable hLeb (euclidean_lebesgue_borel_regular R m) hB.
have hVolU : mu setT=mass%:E by rewrite /measure_restrict setIT.
have hTest := @mk2_6_11_elliptic_system_test_of_distribution_test R m k U hU theta.
have [phi [hv hg]] := @mk2_6_11_weak_vector_test_coordinates R m k U hU theta.
have eV j : (fun x => vv theta x j)=sv (phi j).
  apply: funext=> x.
  case: (pselect (U x))=> hx; first by rewrite hv.
  have ez := smooth_test_value_outside hV theta hx.
  have es := smooth_test_value_outside hS (phi j) hx.
  change (vv theta x=0) in ez; change (sv (phi j) x=0) in es.
  change (vv theta x j=sv (phi j) x).
  by rewrite ez es ffunE.
have eG i j : (fun x => D theta x (e i) j)=d i (phi j).
  apply: funext=> x.
  case: (pselect (U x))=> hx.
  - rewrite (@elliptic_test_restricted_gradient R m k U (vv theta) hTest).1 // .
    by rewrite hg.
  have ez := (@elliptic_test_restricted_gradient R m k U (vv theta) hTest).2 x hx.
  have es := smooth_test_value_outside hS (diff (symmetric_monomial_tuple e (c i)) (phi j)) hx.
  change (d i (phi j) x=0) in es.
  by rewrite ez es hom_zeroE ffunE.
have hV0 j := @gt_7_24_smooth_test_lp R m U hU (phi j) p (ltW hp).
have hF i j := @gt_7_24_smooth_test_lp R m U hU (diff (symmetric_monomial_tuple e (c i)) (phi j)) p (ltW hp).
have hD0 i j := @gt_7_22_compact_test_coordinate_weak_derivative_lone R m U hU (phi j) i.
have hDq i j : L (fun x => D theta x (e i) j) by rewrite eG; exact: hF.
have [hLen hNorm] := @mk2_6_11_hilbert_gradient_norm_from_coordinates R m k mu hm p (ltW hp)
  (D theta) (fun q : J => hDq q.1 q.2).
split=> //; split=> // j.
rewrite eV; split=> //.
pose A := @gt_7_22_first_order_coordinate_family R m (sv (phi j)) (fun i => d i (phi j)).
have hA := @gt_7_22_first_order_coordinate_familyW R m U hU hUM p mass _ _ hp (ltW hMass) hVolU
  (hV0 j) (fun i => conj (hD0 i j) (hF i j)).
have hTr : @in_zero_trace_sobolev_space R m U hU 1%N p (sv (phi j)).
  apply: (@gt_7_5_zero_trace_of_component_approximation R m U hU p hp 1%N
    (fun _ => phi j) (fun _ => A) (sv (phi j)) A (fun _ => hA) hA)=> i b.
  have e0 : (fun x => A i b x-A i b x)=fun _ => 0 by apply: funext=> x; rewrite subrr.
  rewrite e0 /finite_total_scalar_lp_norm (@total_scalar_lp_norm_zero R E mu hm p%:E ltac:(by rewrite lee_fin ltW)).
  exact: real_constant_order_limit.
have hP := @mk2_6_11_coordinate_poincare R m U hU hB p mass hmDim hp hMass hVol
  (sv (phi j)) (fun i => d i (phi j)) hTr (fun i => conj (hF i j) (hD0 i j)).
pose F0 x := [ffun i => d i (phi j) x].
have hLF : L (fun x => NX (F0 x)).
  apply: (@gt_sobolev_gradient_length_lp R E m mu hm p (ltW hp))=> i.
  have e0 : (fun x => F0 x i)=d i (phi j) by apply: funext=> x; rewrite /F0 ffunE.
  by rewrite e0; exact: hF.
have hL0 := @total_scalar_lp_scale R E mu hm p%:E (m%:R) _ hLen.
have hB0 : N (fun x => NX (F0 x)) <= N (fun x => m%:R * len theta x).
  apply: (@finite_total_scalar_lp_norm_order R E mu hm p%:E _ _ hLF hL0)=> x.
  rewrite (ger0_norm (inner_norm_nonnegative hX _))
    (ger0_norm (mulr_ge0 (ler0n R m) (inner_norm_nonnegative hH _))).
  have h := @euclidean_norm_coordinate_sum R m (F0 x).
  rewrite inner_norm_topologyE in h.
  apply: le_trans h _.
  have eS : (m%:R * len theta x)=\sum_(i < m) len theta x by rewrite sumr_const card_ord mulr_natl.
  rewrite eS; apply: ler_sum=> i _.
  by rewrite /F0 ffunE -eG; exact: hom_entry_le_norm.
rewrite (@function_seminorm_scale R E L N (@finite_total_scalar_lp_norm_laws R E mu hm p%:E) _ _ hLen)
  (ger0_norm (ler0n R m)) in hB0.
apply: le_trans hP _.
rewrite -mulrA.
exact: (@ler_wpM2l R _ (real_power_nonnegative _ _) _ _ hB0).
Qed.
End DirichletCompactTestPoincare.
