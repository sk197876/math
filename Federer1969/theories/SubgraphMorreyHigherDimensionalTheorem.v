(** Federer (1969), 4.5.15, pp. 510–511. Use the
    integrability conclusion of the preceding
    Sobolev estimate for the supercritical height. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness InnerNorm InnerMetric
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers ExteriorDeterminant
  CurrentSpaces CurrentBoundary CurrentDensityAction SmoothCompactSet
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext EuclideanBallVolume
  MeasureUP MeasureBasic MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  TotalScalarLpUP PartialFunctionUP PartialFunctionBasic RealPower TopologicalBorel SubgraphCurrentHead
  SubgraphMorreyWeakGradient SubgraphMorreyWeakTheorem
  SubgraphMorreySobolevExponent SubgraphMorreyLpFromPower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphMorreyHigherDimensionalTheorem.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable j : nat.
Local Notation n := j.+2.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hN).
Local Notation XI := (inner_metric_space ip).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation alpha := (@euclidean_unit_ball_volume R n).
Local Notation Full := (fun _ : X => True).
Local Notation hU := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation C := (@current_space R h2 n Full hU n).
Local Notation bd := (@current_boundary R h2 n j.+1 Full hU).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Variable K : smooth_compact_set hN Full.
Variable f : X -> R.
Variable G : X -> X.
Local Notation fTop := (fun x : X => f x *: top).
Local Notation w := (fun x : X => @subgraph_morrey_boundary_gradient R h2 j.+1 (G x)).
Local Notation q := (fun x : X => N (G x)).
Local Notation g := (fun x : X => `|f x| + q x).
Variable p : R.
Hypothesis hp : (n%:R : R) < p.
Local Notation delta := (1-n%:R/p).

(** Source for [subgraph_morrey_from_sobolev]:
    the p>n estimate in Federer 4.5.15, p. 511.
    Apply the preceding p<n statement on p. 510
    to the compactly supported gradient with
    exponent (s=np/(n+p)). Only its finite
    integral conclusion is used here. *)
Theorem subgraph_morrey_from_sobolev (T : C) :
  (forall x, ~ smooth_compact_carrier K x -> f x = 0) ->
  (forall x, ~ smooth_compact_carrier K x -> G x = 0) ->
  @is_current_density_action R h2 n n Leb fTop T ->
  @is_current_density_action R h2 n j.+1 Leb w (bd T) ->
  is_measure_measurable_function Leb (total_scalar_function f) ->
  is_measure_measurable_function Leb (partial_function_total (fun x : XT => (G x : XT))) ->
  total_scalar_lp Leb p%:E q ->
  (forall (s d : R), 1 <= s -> s < n%:R -> 0 <= d ->
    is_measure_integral Leb (real_total_integrand (fun x => real_power (q x) s)) d%:E ->
    exists a : R, is_measure_integral Leb
      (real_total_integrand (fun x => real_power `|f x| (n%:R * s/(n%:R-s)))) a%:E) ->
  exists (D : R) (F : X -> R), 0 <= D /\
    is_measure_integral Leb (real_total_integrand (fun x => real_power (g x) p)) D%:E /\
    (forall x, partial_function_graph (subgraph_current_mean f) x (F x)%:E) /\
    (forall a b, `|F a-F b| <=
      real_power 2 (2-delta) * real_power (D/alpha) p^-1 / delta *
        real_power (N (a-b)) delta).
Proof.
move=> hOff hGoff hAct hBd hf hGMeas hGp hSob.
have hN2 : (2 <= n%:R :> R).
  by change ((2%:R : R) <= n%:R); rewrite ler_nat.
have [hs [hsn [hsp eExp]]] := @subgraph_morrey_sobolev_exponent R n%:R p hN2 hp.
pose s := (n%:R : R) * p/(n%:R+p).
have hs0 : 0 < s := lt_trans ltr01 hs.
have hKc := smooth_compact_is_compact K.
have hKf := @euclidean_distribution_measure_compact_finite R n _ hKc.
have hK := @euclidean_distribution_measure_borel R n _
  (closed_borel_set (compact_closed (@metric_hausdorff R XT) hKc)).
have hFin : (Leb (smooth_compact_carrier K) \is a fin_num)%E.
  by rewrite (ge0_fin_numE (measure_nonnegative hm _)).
have hVal := esym (fineK hFin).
have hQoff x : ~ smooth_compact_carrier K x -> q x = 0.
  by move=> hx; rewrite hGoff // inner_norm0.
have [d [hd hD]] := @subgraph_morrey_supported_lower_power R XI Leb hm _ _
  s p q hK hVal hs0 (ltW hsp) (fun x => inner_norm_nonnegative ip (G x)) hQoff hGp.
have [a hA] := hSob s d (ltW hs) hsn hd hD.
change (n%:R * s/(n%:R-s) = p) in eExp.
rewrite eExp in hA.
have hp1 : 1 <= p := le_trans (ltW hs) (ltW hsp).
have hFp := @subgraph_morrey_supported_lp_from_power R XI Leb hm p f _ a
  hp1 hf hK hKf hOff hA.
exact: (@federer_4_5_15_morrey_weak_gradient R h2 j.+1 K f G p hp T
  hOff hGoff hAct hBd hGMeas hFp hGp).
Qed.
End SubgraphMorreyHigherDimensionalTheorem.
