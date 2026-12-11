(** Gilbarg and Trudinger (2001), Lemma 7.24, p. 169.
    Exhaust a finite-measure open domain by compact subsets and choose
    small enough steps for the same local quotient bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions EuclideanCompactLebesgueData
  FiniteCoordinates NormDifferentialUP SmoothCompactSet SmoothCompactExhaustionUP SmoothCompactExhaustionSealed
  LpConjugatePair MeasureUP MeasureRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarCutoff.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation MollificationLpRestriction.
From GT2001 Require Import SobolevQuotientIntegration SobolevLocalDifferenceQuotients.
From GT2001 Require Import SobolevWeakQuotientLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Criterion.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation ex := (@coordinate_basis R n).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hUM : measure_measurable Leb (U : set T).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation delta := (@gt_7_24_difference_quotient R n).
Variables (p q mass K : R) (u : X -> R) (j : 'I_n).
Local Notation L rho := (total_scalar_lp rho p%:E).
Local Notation N rho := (finite_total_scalar_lp_norm rho p%:E).
Local Notation u0 := (total_scalar_cutoff U u).
Local Notation cut C := (measure_restrict Leb (smooth_compact_carrier C : set T)).

Section IndependentInputExponent.
Variables (s t : R).
Local Notation Ll rho := (total_scalar_lp rho s%:E).

(** Use the same compact exhaustion for the original function's
    exponent and the exponent of the derivative bound. *)
Theorem gt_7_24_difference_quotient_criterion_exponents :
  1 < p -> is_lp_conjugate_pair q%:E p%:E ->
  1 < s -> is_lp_conjugate_pair t%:E s%:E ->
  0 <= mass -> mu setT=mass%:E -> 0 <= K -> Ll mu u ->
  (forall C : smooth_compact_set GX U, exists d : R, 0 < d /\
    forall h, 0 < h -> h < d ->
      Ll (cut C) (delta (ex j) h u0) /\
      L (cut C) (delta (ex j) h u0) /\ N (cut C) (delta (ex j) h u0) <= K) ->
  exists w : X -> R, L mu w /\ N mu w <= K /\ has_weak_derivative hU (gt_one_coordinate_multiindex j) u w.
Proof.
move=> hp hpq hs hst hMa hMass hK hu hBound.
pose C := @SmoothCompactExhaustion.value R X NX GX n ex (@coordinate_basisP R n) U hU.
have hC := @SmoothCompactExhaustion.laws R X NX GX n ex (@coordinate_basisP R n) U hU.
pose B i := (smooth_compact_carrier (C i) : set T).
have [d hd] := choice (fun i => hBound (C i)).
pose r (i : nat) := (i.+1%:R : R)^-1.
pose h i := Num.min (d i) (r i)/2.
have hr i : 0 < r i by rewrite /r invr_gt0 ltr0n.
have hMin i : 0 < Num.min (d i) (r i) by rewrite lt_min (hd i).1 hr.
have hPos i : 0 < h i by rewrite /h divr_gt0 ?hMin ?ltr0n.
have hSmall i : h i < d i /\ h i < r i.
  have hHalf : (Num.min (d i) (r i))/2 < Num.min (d i) (r i).
    by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
  by move: hHalf; rewrite lt_min=> /andP [].
pose v i := total_scalar_cutoff (B i) (delta (ex j) (h i) u0).
have hV i : Ll mu (v i) /\ L mu (v i) /\ N mu (v i) <= K.
  have [hFs [hF hFBound]] := (hd i).2 (h i) (hPos i) (hSmall i).1.
  have hBi := @euclidean_smooth_compact_lebesgue_measurable R n U (C i).
  split.
  - have hVs := (@gt_7_2_zero_extension_lp_isometry R T Leb hm s (ltW hs) (B i) hBi _ hFs).1.
    exact: (@gt_7_2_restriction_lp_bound R T Leb hm s (ltW hs) U hUM (v i) hVs).1.
  have [hV0 hNorm] := @gt_7_2_zero_extension_lp_isometry R T Leb hm p (ltW hp) (B i) hBi _ hF.
  have [hLv hLe] := @gt_7_2_restriction_lp_bound R T Leb hm p (ltW hp) U hUM (v i) hV0.
  have hCap : N Leb (v i) <= K by rewrite hNorm.
  exact: conj hLv (le_trans hLe hCap).
apply: (@gt_7_24_weak_derivative_from_quotient_pairing_limit_exponents R n U hU
  p q mass K u v j s t hp hpq hs hst hMa hMass hUM hK hu (fun i => (hV i).2)).
apply: (@gt_7_24_local_difference_quotient_pairing_limit R n U hU hUM s t hst mass u j h v
  hs hMa hMass hu (fun i => (hV i).1)).
- move=> e he.
  pose k := Num.Def.archi_bound e^-1.
  have heInv : 0 < e^-1 by rewrite invr_gt0.
  have hk : e^-1 < k%:R := archi_boundP (ltW heInv).
  exists k=> i hi.
  have hI : 0 < (i.+1%:R : R) by rewrite ltr0n.
  have hStrict : e^-1 < i.+1%:R.
    apply: lt_le_trans hk _; rewrite ler_nat; exact: leq_trans hi (leqnSn i).
  have hIu : (i.+1%:R : R) \in [pred x in GRing.unit | 0 < x] by rewrite inE unitfE gt_eqF.
  have hEu : e^-1 \in [pred x in GRing.unit | 0 < x] by rewrite inE unitfE gt_eqF.
  have hre : r i < e by rewrite -[e]invrK /r (ltr_pV2 hIu hEu).
  by rewrite ger0_norm ?(ltW (hPos i)) // hPos (lt_trans (hSmall i).2 hre).
move=> A.
have [k [W [_ [hAW hWC]]]] := smooth_compact_exhaustion_neighbourhood hC A.
exists k=> i hi x hx.
have hxB : B i x := smooth_compact_exhaustion_monotone hC hi (@hWC x (@hAW x hx)).
by rewrite /v total_scalar_cutoff_on.
Qed.
End IndependentInputExponent.

Theorem gt_7_24_difference_quotient_criterion :
  1 < p -> is_lp_conjugate_pair q%:E p%:E ->
  0 <= mass -> mu setT=mass%:E -> 0 <= K -> L mu u ->
  (forall C : smooth_compact_set GX U, exists d : R, 0 < d /\
    forall h, 0 < h -> h < d ->
      L (cut C) (delta (ex j) h u0) /\ N (cut C) (delta (ex j) h u0) <= K) ->
  exists w : X -> R, L mu w /\ N mu w <= K /\ has_weak_derivative hU (gt_one_coordinate_multiindex j) u w.
Proof.
move=> hp hpq hMa hMass hK hu hBound.
apply: (@gt_7_24_difference_quotient_criterion_exponents p q hp hpq hp hpq
  hMa hMass hK hu).
move=> C.
have [d [hd hD]] := hBound C.
exists d; split=> // h hh hhD.
have hV := hD h hh hhD.
exact: (conj hV.1 hV).
Qed.
End Criterion.
