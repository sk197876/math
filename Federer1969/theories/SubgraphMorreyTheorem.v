(** Federer (1969), 4.5.15, p. 511. The midpoint
    of 4.5.9, p. 482, is globally Hölder, with the
    exact coefficient of the printed estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness InnerNorm InnerMetric
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers ExteriorDeterminant AlternatingZero
  SmoothCompactSet CurrentSpaces CurrentDensityAction CurrentDiracDensity CurrentPointEvaluation
  NormalCurrentsUP FlatCurrentsUP CurrentFlatNorm
  EuclideanLebesgueDimensions EuclideanBallVolume RealMetricBackground RealPower
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP SummableRealFunctionUP
  MeasureDensity MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureLpNorm
  PartialNormPower PartialFunctionUP PartialFunctionBasic
  TotalScalarLpUP MapSliceDefinition MapSliceContinuity SliceTopComposition
  SliceHolderNormalVariation SubgraphCurrentHead SubgraphMorreyIdentitySlices
  SubgraphMorreySliceTest SubgraphMorreySliceValues SubgraphMorreyRepresentative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphMorreyTheorem.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable j : nat.
Local Notation n := j.+1.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation XI := (inner_metric_space ip).
Local Notation L := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation alpha := (@euclidean_unit_ball_volume R n).
Local Notation Full := (fun _ : X => True).
Local Notation hU := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation Id := (fun x : X => x).
Local Notation hId := (@slice_top_inclusion_lipschitz R n Full).
Local Notation C d := (@current_space R h2 n Full hU d).
Local Notation ev := (@current_value R h2 n Full hU 0).
Local Notation Dirac x := (@full_dirac_current R h2 n x).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Variable K : smooth_compact_set hN Full.
Variable T : C n.
Hypothesis hTN : @normal_currents_supported_in R h2 n Full hU n K T.
Local Notation mu := (@slice_holder_normal_variation R h2 n n j Full hU T hTN.1 Id).
Local Notation hTF := (@map_slice_normal_flat R h2 n Full hU n K T hTN).
Local Notation hFlat := (ex_intro _ K hTF).
Variable p : R.
Hypothesis hp : (n%:R : R) < p.
Variable f : X -> R.
Hypothesis hf : is_measure_measurable_function Leb (partial_function_total (fun x : XI => (f x : L))).
Hypothesis hSum : is_measure_summable Leb (real_total_integrand f).
Hypothesis hOff : forall x, ~ smooth_compact_carrier K x -> f x = 0.
Hypothesis hAct : @is_current_density_action R h2 n n Leb (fun x => f x *: top) T.
Variable G : X -> X.
Local Notation g := (fun x : X => `|f x| + N (G x)).
Hypothesis hmg : is_measure_measurable_function Leb (total_scalar_function g).
Hypothesis hMu : mu = measure_with_density Leb (real_total_integrand g).
Variable D : R.
Hypothesis hD : 0 <= D.
Hypothesis hInt : is_measure_integral Leb (real_total_integrand (fun x => real_power (g x) p)) D%:E.
Local Notation delta := (1-n%:R/p).
Local Notation gamma := (real_power (D/alpha) p^-1).
Local Notation beta := (real_power 2 (2-delta) * gamma / delta).

(** Source for [subgraph_morrey_supercritical_from_variation]:
    the p>n estimate in Federer 4.5.15, p. 511, with the
    midpoint defined in 4.5.9, p. 482. The compact scalar
    test reads the exact slice coefficient of 4.5.9(24),
    p. 484. The checked variation identity is the input
    from 4.1.7, p. 358, and 4.5.9(26), (30),
    pp. 484–486. *)
Theorem subgraph_morrey_supercritical_from_variation :
  exists F : X -> R,
    (forall x, partial_function_graph (subgraph_current_mean f) x (F x)%:E) /\
    (forall a b, `|F a-F b| <= beta * real_power (N (a-b)) delta) /\
    (forall b, @is_map_slice_at R h2 n n 0 Full hU Id hId T hFlat b
      (F b *: Dirac b)).
Proof.
have hg x : 0 <= g x := addr_ge0 (normr_ge0 _) (inner_norm_nonnegative ip (G x)).
have hp1 : 1 <= p.
  apply: (le_trans _ (ltW hp)).
  by change ((1%:R : R) <= n%:R); rewrite ler_nat.
have hP : is_measure_integral Leb
    (partial_norm_power (fun z : R => `|z|) p (total_scalar_function g)) D%:E.
  apply: (measure_integral_graph_equivalent _ hInt)=> x z.
  rewrite real_total_integrand_graph.
  split.
  - move=> hz; exists (g x); split; first reflexivity.
    by rewrite (ger0_norm (hg x)).
  - move=> [a [ha hz]]; have e : g x = a := ha.
    by rewrite -e (ger0_norm (hg x)) in hz.
have hLp := @measure_lp_norm_of_integral R XI R^o (fun z : R => `|z|)
  (@scalar_absolute_value_norm R) Leb p (total_scalar_function g) D%:E
  hLeb hp1 hmg hP.
have [hd [hBeta [A [hA hMod]]]] := @subgraph_morrey_identity_slices R h2 j K T hTN
  p hp g hg hmg hMu D hD hLp.
have [chi [hChi hChi1]] := @subgraph_morrey_compact_scalar_test R h2 n Full hU K.
pose F x := ev (A x) chi.
have hHolder a b : `|F a-F b| <= beta * real_power (N (a-b)) delta.
  have hc := mulr_ge0 hBeta (real_power_nonnegative (N (a-b)) delta).
  exact: (@subgraph_morrey_evaluate_slice_bound R h2 n Full hU K chi
    (A a) (A b) _ hChi hc (hMod a b)).
have hF := @subgraph_morrey_holder_continuous R n F beta delta hBeta hd hHolder.
have hA' := @subgraph_morrey_slice_values_almost R h2 n K T hFlat f A hf hSum hOff hAct
  (fun y => (hA y).1).
have hAE : measure_almost_everywhere Leb [set x : XI | f x = F x].
  apply: (@measure_almost_everywhere_mono R XI Leb hLeb _ _ _ hA')=> x hx.
  change (f x = ev (A x) chi).
  rewrite (hx : A x = f x *: Dirac x) current_value_scale full_dirac_current_evaluation.
  case: (pselect (smooth_compact_carrier K x))=> hKx.
  - by rewrite hChi1 // mulr1.
  - by rewrite (@hOff x hKx) mul0r.
have hMean := @subgraph_morrey_midpoint_of_continuous R n f F hF hAE.
have hA'' : measure_almost_everywhere Leb [set x : XI | A x = F x *: Dirac x].
  have h := @measure_almost_everywhere_and R XI Leb hLeb _ _ hA' hAE.
  apply: (measure_almost_everywhere_mono hLeb _ h)=> x [hAx hx].
  change (A x = F x *: Dirac x).
  by rewrite (hAx : A x = f x *: Dirac x) (hx : f x = F x).
have hPoint := @subgraph_morrey_slice_values_everywhere R h2 n K A F beta delta
  hBeta hd hMod hF hA''.
exists F; split; first exact hMean.
split; first exact hHolder.
by move=> b; rewrite -(hPoint b); exact: (hA b).1.
Qed.
End SubgraphMorreyTheorem.
