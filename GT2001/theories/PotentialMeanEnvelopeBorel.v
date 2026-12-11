(** Gilbarg and Trudinger (2001), Lemma 7.16, pp. 162–163,
    (7.41). The time envelope on the distance cutoff is Borel
    on the product of the time line and the ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology num_normedtype normed_module realfun.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerMetric HilbertFormCompactness RealNormUP NormMetric NormMetricContinuity NormClosureLaws
  EuclideanDistributionMeasureContext RealMetricBackground BorelFunctionUP BorelFunctionBasic
  BorelFiniteRealProduct TopologicalBorel TopologicalProductMaps RealReciprocalBorel
  CharacteristicBorel CharacteristicFunctionUP CharacteristicFunctionSealed TotalScalarCutoff.
From GT2001 Require Import PotentialMeanTimeEnvelope.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanEnvelopeBorel.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation M := (real_line_metric R).
Local Notation MT := [the topologicalType of (M*T)%type].
Variables (x : T) (s : R).
Variable f : T -> M.
Hypothesis hf : is_borel_function f.
Local Notation distance z := (NX (z-x)).
Local Notation C := [set p : M*T | distance p.2/s <= p.1 <= 1].

Local Lemma gt_7_16_distance_continuous : continuous (fun z : T => (distance z : M)).
Proof.
have hN y : {for y, continuous (fun z : XT => (NX ((-x)+z) : M))}.
  exact: (continuous_comp (@real_norm_metric_translate_continuous R _ NX GX (-x) y)
    (@real_norm_metric_norm_continuous R _ NX GX ((-x)+y))).
have e : (fun y : XT => (distance y : M)) = (fun y : XT => (NX ((-x)+y) : M)).
  by apply: funext=> y; rewrite addrC.
move=> y; move: (hN y); rewrite -e=> h.
exact: (continuous_comp (@euclidean_distribution_inner_to_norm R n y) h).
Qed.

Theorem gt_7_16_mean_time_envelope_borel :
  is_borel_function (fun p : M*T => (gt_7_16_mean_time_envelope n (distance p.2) s (f p.2) p.1 : M)).
Proof.
have hDist : continuous (fun p : M*T => (distance p.2 : M)).
  move=> p; exact: (continuous_comp (@second_projection_continuous M T p)
    (@gt_7_16_distance_continuous p.2)).
have hCL : closed [set p : M*T | distance p.2/s <= p.1].
  have -> : [set p : M*T | distance p.2/s <= p.1] =
      (fun p : M*T => p.1-distance p.2/s) @^-1` [set w : R | 0 <= w].
    by apply/seteqP; split=> p /=; rewrite subr_ge0.
  apply: preimage_closed; last exact: closed_ge.
  move=> p _.
  have hScaled : {for p, continuous (fun q : M*T => (distance q.2/s : M))}.
    apply: (@continuousM R MT (fun q => distance q.2) (fun _ => s^-1) p).
    - exact: hDist.
    exact: cst_continuous.
  exact: (@continuousB R R^o MT _ _ p (@first_projection_continuous M T p) hScaled).
have hCR : closed [set p : M*T | p.1 <= 1].
  change (@closed MT ((fun p : M*T => p.1) @^-1` [set w : M | w <= 1])).
  apply: preimage_closed; last exact: closed_le.
  by move=> p _; exact: first_projection_continuous.
have hC : borel_set C.
  apply: closed_borel_set.
  have h := closedI hCL hCR.
  have e : C = [set p : M*T | distance p.2/s <= p.1] `&` [set p : M*T | p.1 <= 1].
    apply/seteqP; split=> p.
    - exact: (@elimT _ _ andP).
    exact: (@introT _ _ andP).
  by rewrite e.
pose chi := @CharacteristicFunction.value R MT C.
have hChi := (@characteristic_function_borel_iff R MT C chi
  (@CharacteristicFunction.laws R MT C)).1 hC.
have hF := @borel_function_composition MT T M (fun p : M*T => p.2) f
  (continuous_borel_function (@second_projection_continuous M T)) hf.
have hPower0 : continuous (fun p : M*T => (p.1^+n.+1 : M)).
  move=> p; exact: (continuous_comp (@first_projection_continuous M T p) (@exprn_continuous R n.+1 p.1)).
have hPower := @borel_function_composition MT M M _ _
  (continuous_borel_function hPower0) (@real_reciprocal_borel R).
have hProd := @borel_finite_real_product R MT _ _
  (@borel_finite_real_product R MT _ _ (continuous_borel_function hDist) hF) hPower.
have e : (fun p : M*T => (gt_7_16_mean_time_envelope n (distance p.2) s (f p.2) p.1 : M)) =
    fun p : M*T => (distance p.2*f p.2*(p.1^+n.+1)^-1*chi p : M).
  apply: funext=> p.
  have hChar := @CharacteristicFunction.laws R MT C.
  case: (pselect (C p))=> h; rewrite /chi.
  - by rewrite /gt_7_16_mean_time_envelope total_scalar_cutoff_on // (characteristic_on_set hChar h) mulr1.
  by rewrite /gt_7_16_mean_time_envelope total_scalar_cutoff_off // (characteristic_off_set hChar h) mulr0.
rewrite e.
exact: (@borel_finite_real_product R MT _ _ hProd hChi).
Qed.
End MeanEnvelopeBorel.
