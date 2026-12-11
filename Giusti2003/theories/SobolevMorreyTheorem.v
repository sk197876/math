(** Giusti (2003), Theorem 3.8, p. 93. The lens estimate and the
    compact support argument give (3.15) and (3.16) for the actual
    gradient. It suffices that the compactly supported function be C^1. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanLebesgueBoxes EuclideanBallVolume EuclideanDistributionMeasureContext
  InnerMetric InnerNorm HilbertFormCompactness InnerNormedTopology InnerNormTopologyAdapters RealNormUP NormMetric LocalUniquenessExample
  Hom NormDifferentialUP NormDifferentialDirectional NormClassOneUP NormClassZeroTopology
  NormOpenDomainLaws NormBoundedLinearTopology NormDifferentialLocalAgreement NormDifferentialLinear
  EllipticScalarGradient CompactMaximum RealMetricBackground MeasureAlmostUP
  MeasureUP MeasurableFunctionUP MeasurableRealNormed PartialFunctionBasic TopologicalBorel BorelFunctionBasic
  BorelRegularMeasureUP SobolevTaylorMeasurability CountablyMeasurableFunctions BoundedSupportLp
  RealPower TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From Giusti2003 Require Import SobolevMorreyActualGradient SobolevMorreyEstimate SobolevMorreySupport.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevMorreyTheorem.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation H := (Hom X R^o).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@elliptic_scalar_gradient_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation ST := (real_norm_metric_space GS).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variable p : R.
Hypothesis hmp : m%:R < p.
Local Notation gamma := (1-m%:R/p).
Local Notation C := ((2:R)^+m.+1*real_power omega (-p^-1)/gamma).
Variables (u : X -> R^o) (D : X -> H).
Hypothesis hU : is_norm_class_one_field NX NS setT u D.
Variable K : set E.
Hypotheses (hK : compact K) (hOff : forall x, ~ K x -> u x=0).
Local Notation g := (fun x => inner_norm hH (D x)).
Local Notation G := (finite_total_scalar_lp_norm Leb p%:E g).

Local Lemma giusti_3_8_gradient_zero_off_compact x : ~ K x -> D x = 0.
Proof.
move=> hx.
have hClosed : closed K := compact_closed (@metric_hausdorff R E) hK.
have hOpen : @open XT (~` K)%classic :=
  (@inner_norm_openP R X _ hX (~` K)%classic).1 (closed_openC hClosed).
have hNear : (nbhs (x : XT)) (~` K)%classic.
  by rewrite openE in hOpen; exact: hOpen x hx.
have [r [hr hBall]] := (@norm_domain_interior_neighbourhood R X NX GX (~` K)%classic x).2 hNear.
symmetry; apply: (@norm_differential_unique R X R^o NX NS GX GS setT u x _ _ _ (norm_class_one_differential hU Logic.I)).
apply: (@norm_differential_local_agreement R X R^o NX NS GX setT setT (fun _ => 0) u x 0 r)=> //.
- move=> t ht _; symmetry; exact: hOff (hBall t ht).
exact: (@norm_differential_constant R X R^o NX NS GX GS setT x 0 (@norm_full_domain_interior R X NX x)).
Qed.

Theorem giusti_3_8_morrey_compact_support :
  total_scalar_lp Leb p%:E g /\
  (forall x y, `|u x-u y| <= C*G*real_power (NX (x-y)) gamma) /\
  (forall d, 0 <= d -> (forall x y, K x -> K y -> NX (x-y) <= d) ->
    forall x, `|u x| <= C*G*real_power d gamma).
Proof.
have hp : 1 < p by apply: le_lt_trans _ hmp; rewrite ler1n.
have hp0 := lt_trans (@ltr01 R) hp.
have hGa : 0 < gamma by rewrite subr_gt0 ltr_pdivrMr // mul1r.
have [hG [hg0 hgD]] := @giusti_3_8_actual_gradient_length R m u D hU.
have hGC : continuous (g : E -> ST).
  move=> x; exact: (continuous_comp (@euclidean_distribution_inner_to_norm R m x)
    (@norm_class_zero_continuous_at R X R^o NX NS GX GS setT g x hG Logic.I)).
have hClosed : closed K := compact_closed (@metric_hausdorff R E) hK.
have hMeas := @borel_regular_borel_measurable R E Leb hLeb (@euclidean_lebesgue_borel_regular R m).
have hGM : is_measure_measurable_function Leb (partial_function_total (g : E -> ST)).
  exact: (@sobolev_borel_total_measurable R E ST Leb hLeb hMeas g (continuous_borel_function hGC)).
have hGOff x : ~ K x -> g x=0.
  by move=> hx; rewrite (@giusti_3_8_gradient_zero_off_compact x hx) inner_norm0.
have [M [hM hB]] : exists M, 0 < M /\ forall x, `|g x| <= M.
  case: (pselect (K !=set0))=> hN.
  - have hGc : continuous (g : E -> RT).
      by move=> x; exact: (continuous_comp (hGC x) (@scalar_norm_to_line_continuous R (g x))).
    have [y [hy hMax]] := @continuous_compact_maximum R E K (g : E -> RT) hN hK hGc.
    exists (g y+1); split.
    - apply: lt_le_trans (@ltr01 R) _.
      by rewrite lerDr; exact: hg0.
    move=> x; rewrite (ger0_norm (hg0 x)).
    case: (pselect (K x))=> hx.
    - apply: le_trans (hMax x hx) _.
      by rewrite lerDl ler01.
    by rewrite hGOff // addr_ge0 ?hg0 ?ler01.
  exists 1; split; first exact: ltr01.
  by move=> x; rewrite hGOff ?normr0 ?ler01 // => hx; apply: hN; exists x.
have hLp : total_scalar_lp Leb p%:E g.
  apply: (@total_scalar_lp_finite_equivalence R E Leb hLeb p g).2.
  split; first exact: ltW hp.
  split.
  - exact: (@measurable_real_function_in_normed_space R E Leb hLeb _ hGM).
  split.
  - exact: (@bounded_finite_support_lp_norm R E Leb hLeb p M K g (ltW hp) hM
      (hMeas K (closed_borel_set hClosed)) (@euclidean_compact_finite R m K hK) hGM hGOff hB).
  apply: (@countably_measurable_function_on_countable_source R E ST Leb hLeb (0:ST) _ _
    (euclidean_lebesgue_countably_measurable R m) hGM).
  apply: accessible_closed_set1; apply: hausdorff_accessible; exact: metric_hausdorff.
have hOsc := @giusti_3_8_morrey_oscillation R m p hp hmp u D g hU hG hLp hg0 hgD.
split; first exact hLp.
split; first exact hOsc.
have hC : 0 <= C.
  apply: divr_ge0 (ltW hGa); apply: mulr_ge0 (real_power_nonnegative _ _).
  by rewrite exprn_ge0 ?ler0n.
have hG0 := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws hLeb p%:E) hLp.
move=> d hd hDiam x.
exact: (@giusti_3_8_support_supremum R n u D hU K hK hOff (C*G) gamma d
  (mulr_ge0 hC hG0) hGa hd hDiam hOsc x).
Qed.
End SobolevMorreyTheorem.
