(** Federer (1969), 4.3.10, p. 448: extend the slices
    on the full-measure existence set to every point
    of the open target by flat completeness. Identify
    each extension value by the original ball limit. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentPointEvaluation CurrentFlatNorm CurrentFlatFormSeminormLaws
  CurrentFlatSequenceLimitUP CurrentFlatSequenceLimits CurrentWeakSequenceLimit
  FlatCurrentsUP FlatCurrentCauchyLimit MeasureUP MeasureBasic MeasureAlmostUP
  EuclideanLebesgueDimensions EuclideanNoncenteredVitali MetricClosedBalls MetricOpenShrinking
  RealPower RealPowerContinuity HolderPowerCutoff NaturalScaledReciprocalTail
  MapSliceLimitExtension SliceHolderFlatLimits SliceHolderMidpointBalls.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceHolderExtension.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n k : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation Y := (R_n R n).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation B y r := (@metric_closed_ball R [the metricType R of YT] y r).
Local Notation mid a b := ((2:R)^-1 *: (a+b)).
Local Notation radius a b := (NY (a-b)/2).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Local Notation C := (@current_space R h2 N U hU k).
Local Notation E := (@current_value R h2 N U hU k).
Local Notation F := (@current_flat_norm R h2 N k U hU K).
Local Notation Q := (@current_flat_test_seminorm R h2 N k U hU K).
Local Notation hQ := (@current_flat_test_is_seminorm R h2 N k U hU K).
Local Notation Flat := (@is_flat_current_supported_in R h2 N k U hU K).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variables (ball : Y -> R -> C) (slice : Y -> C).
Local Notation exists_at a A := (forall phi,
  map_slice_radial_limit (fun rho => E (ball a rho) phi) (E A phi)).
Local Notation G := ([set a : YT | exists_at a (slice a) /\ Flat (slice a)]).
Hypothesis hGood : measure_almost_everywhere Leb G.
Variable V : set YT.
Hypothesis hV : open V.
Variables beta delta : R.
Hypotheses (hBeta : 0 <= beta) (hDelta : 0 < delta).
Local Notation modulus a b := (beta * real_power (NY (a-b)) delta).
Hypothesis hBound : forall (a b : YT) rho, 0 < rho ->
  B (mid a b) (radius a b+rho) `<=` V ->
  (F (ball a rho-ball b rho) <= (modulus a b)%:E)%E.

(** Source for [slice_holder_extension_good_point]: the use
    of the full-measure existence set in Federer 4.3.10,
    p. 448, using the positive volume from 2.7.16(1), p. 135. *)
Local Lemma slice_holder_extension_good_point (a : YT) r :
  0 < r -> exists b : YT, B a r b /\ G b.
Proof.
move=> hr; case: (pselect (exists b : YT, B a r b /\ G b))=> // hNone.
exfalso.
have hSub : B a r `<=` ~` G by move=> b hb hG; apply: hNone; exists b.
have hZero := measure_mono hLeb hSub.
change (Leb (~` G) = 0%E) in hGood.
rewrite hGood in hZero.
have hp := @euclidean_closed_ball_positive R n a r hr.
by move: hp; rewrite (le_gtF hZero).
Qed.

(** Source for [slice_holder_extension]: the last inference
    of Federer 4.3.10, p. 448. Complete a sequence of
    flat slices of 4.3.2(4), p. 438, in 4.1.12, p. 368.
    The uniform bound for all sufficiently small rho
    identifies that limit with the slice of 4.3.1, p. 437. *)
Theorem slice_holder_extension (y : YT) : V y -> exists A : C, Flat A /\ exists_at y A.
Proof.
move=> hy.
have [d [hd hD]] := @metric_open_contains_closed_ball R YT V y hV hy.
pose s := d/4.
have hs : 0 < s by rewrite /s divr_gt0 // ltr0n.
have hRegion : B y (s+s+s) `<=` V.
  move=> w hw; apply: hD.
  change (is_true (mdist y w <= s+s+s)) in hw.
  have h3 : s+s+s = 3*s by ring.
  have h4 : 4*s = d by rewrite /s mulrCA divff ?mulr1 ?pnatr_eq0.
  apply: le_trans hw _; rewrite h3 -h4.
  by rewrite (ler_pM2r hs) ler_nat.
have hPair (a b : YT) rho : B y s a -> B y s b -> 0 < rho -> rho < s ->
    (F (ball a rho-ball b rho) <= (modulus a b)%:E)%E.
  move=> ha hb hr hrs; apply: hBound hr _.
  move=> w hw; apply: hRegion.
  have hw' := @slice_holder_midpoint_ball_local R n y a b s rho ha hb w hw.
  change (is_true (mdist y w <= s+s+rho)) in hw'.
  change (is_true (mdist y w <= s+s+s)).
  exact: le_trans hw' (lerD (lexx _) (ltW hrs)).
pose p i := s/(i.+1%:R).
have hp i : 0 < p i by rewrite /p divr_gt0 // ltr0n.
have hpS i : p i <= s.
  rewrite /p ler_pdivrMr ?ltr0n //.
  by rewrite -[s in X in X <= _]mulr1 ler_pM2l // ler1n.
have [z hz] := choice (fun i : nat => slice_holder_extension_good_point y (hp i)).
have hNear i : B y s (z i).
  exact: le_trans (hz i).1 (hpS i).
have hyS : B y s y.
  change (is_true (mdist y y <= s)); by rewrite mdistxx ltW.
have hCoeff (a b : YT) : 0 <= modulus a b.
  exact: mulr_ge0 hBeta (real_power_nonnegative _ _).
have hSmall eps : 0 < eps -> exists e : R, 0 < e /\
    forall a b : YT, mdist a b <= e -> modulus a b < eps.
  move=> he.
  have hC : 0 < beta+1 := ltr_wpDl hBeta ltr01.
  have he2 : 0 < eps/2 by rewrite divr_gt0 // ltr0n.
  have [e [he0 hCut]] := holder_positive_power_cutoff hC hDelta he2.
  exists e; split=> // a b hDist.
  rewrite real_norm_metric_distanceE in hDist.
  have hPow := real_power_nonnegative (NY (a-b)) delta.
  have h1 := hCut _ (real_seminorm_nonnegative hNY.1 (a-b)) hDist.
  have hBeta' : beta <= beta+1 by rewrite lerDl ler01.
  apply: le_lt_trans (ler_wpM2r hPow hBeta') _.
  by apply: le_lt_trans h1 _; rewrite ltr_pdivrMr ?ltr0n // ltr_pMr // ltr1n.
have hTail eps : 0 < eps -> exists i, forall j, (i<=j)%N -> p j < eps.
  move=> hEps.
  have [i hi] := natural_scaled_reciprocal_tail hs hEps.
  exists i=> j hj; exact: (hi j.+1 (leq_trans hj (leqnSn j))).2.
have hCauchy : @is_current_flat_cauchy_sequence R h2 N k U hU K (fun i => slice (z i)).
  move=> eps he.
  have [e [he0 hE]] := hSmall eps he.
  have he2 : 0 < e/2 by rewrite divr_gt0 // ltr0n.
  have [i hi] := hTail _ he2.
  exists i=> j l hj hl.
  have hTri := metric_triangle (z j) y (z l).
  rewrite (metric_sym (z j) y) in hTri.
  have hjz : mdist y (z j) <= p j := (hz j).1.
  have hlz : mdist y (z l) <= p l := (hz l).1.
  have hjl := le_trans hTri (lerD hjz hlz).
  have hJp := hi j hj.
  have hLp := hi l hl.
  have hDist : mdist (z j) (z l) <= e.
    apply: le_trans hjl _; rewrite [e]splitr.
    exact: ltW (ltrD hJp hLp).
  have hWeak := @slice_holder_flat_radial_bound R h2 N k U hU K
    (ball (z j)) (ball (z l)) (slice (z j)) (slice (z l)) _ s
    (hCoeff _ _) hs (hz j).2.1 (hz l).2.1
    (fun rho h0 h1 => @hPair (z j) (z l) rho (hNear j) (hNear l) h0 h1).
  apply: le_lt_trans hWeak _.
  by rewrite lte_fin; exact: hE _ _ hDist.
have [A [hA hLim]] := flat_current_cauchy_sequence_limit (fun i => (hz i).2.2) hCauchy.
exists A; split=> // phi eps he.
have he3 : 0 < eps/3 by rewrite divr_gt0 // ltr0n.
have hq : 0 <= Q phi := real_seminorm_nonnegative hQ phi.
have hq1 : 0 < Q phi+1 := ltr_wpDl hq ltr01.
have [e [he0 hE]] := hSmall _ (divr_gt0 he3 hq1).
have [i hi] := hTail _ he0.
have [j hj] := (current_flat_sequence_limit_weak hLim) phi (eps/3) he3.
pose l := maxn i j.
have hlP := hi l (leq_maxl i j).
have hlV := hj l (leq_maxr i j).
have hDist : mdist y (z l) <= e := le_trans (hz l).1 (ltW hlP).
have hCoeffSmall := hE y (z l) hDist.
have [r [hr hR]] := (hz l).2.1 phi (eps/3) he3.
exists (Num.min r s); split; first by rewrite lt_min hr hs.
move=> rho hRho; rewrite lt_min=> /andP [hr1 hr2].
have hDiff := @slice_holder_flat_test_bound R h2 N k U hU K _ _ phi
  (@hPair y (z l) rho hyS (hNear l) hRho hr2).
have hEval : E (ball y rho-ball (z l) rho) phi =
    E (ball y rho) phi-E (ball (z l) rho) phi.
  change (@current_point_evaluation R h2 N k U hU phi (ball y rho-ball (z l) rho) =
    @current_point_evaluation R h2 N k U hU phi (ball y rho) -
    @current_point_evaluation R h2 N k U hU phi (ball (z l) rho)).
  exact: linearB.
rewrite hEval in hDiff.
have hFirst : `|E (ball y rho) phi-E (ball (z l) rho) phi| < eps/3.
  have hM := hCoeff y (z l).
  have hS := hCoeffSmall.
  rewrite -(ltr_pM2r hq1) in hS.
  have hCancel : eps/3/(Q phi+1)*(Q phi+1) = eps/3 by rewrite divfK ?gt_eqF.
  rewrite hCancel mulrDr mulr1 in hS.
  apply: le_lt_trans hDiff _.
  apply: le_lt_trans _ hS.
  by rewrite lerDl.
have hSecond := hR rho hRho hr1.
have -> : E (ball y rho) phi-E A phi =
    (E (ball y rho) phi-E (ball (z l) rho) phi) +
    (E (ball (z l) rho) phi-E (slice (z l)) phi) + (E (slice (z l)) phi-E A phi)
  by rewrite !subrKA.
apply: le_lt_trans (ler_normD _ _) _.
apply: le_lt_trans (lerD (ler_normD _ _) (lexx _)) _.
have hSum := ltrD (ltrD hFirst hSecond) hlV.
have hThree : eps/3 + eps/3 + eps/3 = eps.
  by field; rewrite ?pnatr_eq0.
by rewrite hThree in hSum.
Qed.
End SliceHolderExtension.
