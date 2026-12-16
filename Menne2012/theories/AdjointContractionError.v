(** Menne (2012), Lemma 7.8, p. 42.
    Quantify the contraction error on compact Lipschitz fields before
    passing to the zero-trace Sobolev closure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP RealSeminormDifference
  NormMetric NormClassOneUP NormOpenDomainLaws SmoothCompactSet
  NormCompactScalarSummability EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions EuclideanAdditiveGroup EuclideanNormClosedBalls EuclideanClosedBallGrowth
  MetricClosedBalls MeasureUP MeasureIntegralUP MeasureIntegralComparison
  SummableRealFunctionUP SummableRealArithmetic RealTotalCharacteristicBounds
  MeasureExtendedCharacteristicIntegral CharacteristicFunctionConstruction
  CharacteristicFunctionUP CharacteristicFunctionSealed MeasureIntegralGraphEquivalence
  TopologicalBorel.
From Menne2012 Require Import AdjointContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContractionError.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NX := (inner_norm hX).
Local Notation T := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Variables (V : lmodType R) (NV : V -> R).
Hypothesis GV : is_real_norm NV.
Variables (a : X) (s c r L M : R) (u : X -> V).
Local Notation pull := (@menne_adjoint_contraction_source R m a s).
Local Notation K := ([set x : T | NX (x-a) <= r]).
Local Notation err := (fun x => NV (c*:u (pull x)-u x)).

Theorem menne_adjoint_contraction_lipschitz_lone :
  0 < s <= 1 -> 0 < r -> 0 <= L -> 0 <= M ->
  (forall x y, NV (u x-u y) <= L*NX (x-y)) ->
  (forall x, NV (u x) <= M) ->
  (forall x, r < NX (x-a) -> u x = 0) ->
  exists b : R, Int err b /\
    b <= (`|c|*L*(s^-1-1)*r + `|c-1|*M) * ((@euclidean_closed_unit_volume R m)*r^+m).
Proof.
move=> /andP [hs hs1] hr hL hM hLip hBound hOff.
have hsInv : 0 < s^-1 by rewrite invr_gt0.
have hsDiff : 0 <= s^-1-1 by rewrite subr_ge0 -div1r ler_pdivlMr // mul1r.
have ePull x y : pull x-pull y = s^-1*: (x-y).
  rewrite /menne_adjoint_contraction_source opprD addrACA subrr add0r -scalerBr.
  by rewrite opprB addrA subrK.
have eDispl x : pull x-x = (s^-1-1)*:(x-a).
  by rewrite /menne_adjoint_contraction_source scalerBl scale1r opprB [a+_]addrC addrA.
have hOffErr x : ~K x -> err x=0.
  move=> hx.
  have hx2 : r < NX (x-a) by rewrite ltNge; apply/negP.
  have hPull : r < NX (pull x-a).
    rewrite /menne_adjoint_contraction_source (addrC a _) addrK inner_normZ
      (ger0_norm (ltW hsInv)).
    rewrite mulrC ltr_pdivlMr //.
    apply: le_lt_trans _ hx2.
    have h := ler_wpM2r (ltW hr) hs1.
    by move: h; rewrite mul1r mulrC.
  by rewrite (hOff _ hPull) (hOff _ hx2) scaler0 subr0 (real_seminorm_zero GV.1).
pose C := `|c|*L*(s^-1-1)*r+`|c-1|*M.
have hOnErr x : K x -> err x <= C.
  move=> hx.
  have he : c*:u (pull x)-u x =
      c*:(u (pull x)-u x)+(c-1)*:u x.
    by rewrite scalerBr scalerBl scale1r addrA subrK.
  rewrite he /C.
  apply: le_trans (real_seminorm_triangle GV.1 _ _) _.
  rewrite !(real_seminorm_scale GV.1).
  apply: lerD.
  2: { exact: (@ler_wpM2l R `|c-1| (normr_ge0 _) _ _ (hBound x)). }
  have h := hLip (pull x) x.
  rewrite eDispl inner_normZ (ger0_norm hsDiff) in h.
  apply: le_trans (@ler_wpM2l R `|c| (normr_ge0 c) _ _ h) _.
  rewrite -!mulrA.
  apply: (@ler_wpM2l R `|c| (normr_ge0 c)).
  apply: (@ler_wpM2l R L hL).
  exact: (@ler_wpM2l R (s^-1-1) hsDiff _ _ hx).
pose F x := c*:u (pull x)-u x.
pose A := `|c|*L*s^-1+L.
have hA : 0 <= A := addr_ge0 (mulr_ge0 (mulr_ge0 (normr_ge0 _) hL) (ltW hsInv)) hL.
have hErrLip x y : `|err x-err y| <= A*NX (x-y).
  apply: le_trans (real_seminorm_absolute_difference GV.1 (F x) (F y)) _.
  have he : F x-F y = c*:(u (pull x)-u (pull y))-(u x-u y).
    by rewrite /F scalerBr !opprB [LHS]addrACA [RHS]addrACA [(-u x)+_]addrC.
  rewrite he /A mulrDl.
  apply: le_trans (real_seminorm_triangle GV.1 _ _) _.
  rewrite (real_seminorm_scale GV.1) (real_seminorm_negate GV.1).
  apply: lerD; last exact: hLip x y.
  have h := hLip (pull x) (pull y).
  rewrite ePull inner_normZ (ger0_norm (ltW hsInv)) in h.
  by rewrite -!mulrA; exact: (@ler_wpM2l R `|c| (normr_ge0 _) _ _ h).
have hCont : norm_class_zero NX (fun v : R^o => `|v|) setT err.
  move=> x _; split; first exact: norm_full_domain_interior.
  move=> e he.
  have hA1 : 0 < A+1 by lra.
  exists (e/(A+1)); split; first exact: divr_gt0 he hA1.
  move=> h _ hh.
  have he' := hErrLip (x+h) x.
  have eAdd : x+h-x = h by rewrite (addrC x h) addrK.
  rewrite eAdd in he'.
  apply: le_lt_trans he' _.
  have hAA : A <= A+1 by rewrite lerDl ler01.
  apply: le_lt_trans (ler_wpM2r (inner_norm_nonnegative hX h) hAA) _.
  by rewrite mulrC -ltr_pdivlMr.
have eK : K = metric_closed_ball (a : T) r by rewrite euclidean_norm_closed_ballE.
have hK : compact K by rewrite eK; exact: euclidean_norm_closed_ball_compact.
pose S := @Build_smooth_compact_set R X NX GX setT K (fun _ _ => I) hK.
have [b hb] := @norm_compact_scalar_summable R X NX GX Leb hLeb
  (@euclidean_distribution_measure_borel R m)
  (@euclidean_distribution_measure_compact_finite R m) S err hCont hOffErr.
have hKMeas := @euclidean_distribution_measure_borel R m K
  (closed_borel_set (compact_closed (@metric_hausdorff R T) hK)).
have hMass : Leb K = ((@euclidean_closed_unit_volume R m)*r^+m)%:E.
  by rewrite eK euclidean_norm_closed_ball_measure.
pose chi := @CharacteristicFunction.value R X K.
have hChi := @CharacteristicFunction.laws R X K.
have hChiI := @measure_total_characteristic_integral R X Leb hLeb K chi hChi hKMeas.
rewrite hMass in hChiI.
have hChiR : Int chi ((@euclidean_closed_unit_volume R m)*r^+m).
  apply: (measure_integral_graph_equivalent _ hChiI)=> x z.
  by rewrite real_total_integrand_graph.
have hMaj := @real_total_integral_scale R X Leb hLeb _ _ C hChiR.
exists b; split=> //.
have hle : (b%:E <= (C*((@euclidean_closed_unit_volume R m)*r^+m))%:E)%E.
  apply: (@measure_integral_monotone R X Leb hLeb _ _ _ _ hb hMaj).
  apply: (@real_total_pointwise_order_almost R X Leb hLeb)=> x.
  case: (pselect (K x))=> hx.
  - rewrite /chi (characteristic_on_set hChi hx) mulr1; exact: hOnErr hx.
  by rewrite /chi (characteristic_off_set hChi hx) mulr0 (hOffErr x hx).
by move: hle; rewrite lee_fin.
Qed.
End ContractionError.
