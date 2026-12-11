(** Shrinking-strip variation limits supporting Federer (1969), 4.2.1,
    printed p. 395.  Finite total variation lets continuity from above
    control every small annular strip, including arbitrary radii tending to
    zero from above. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import ExtendedRealOrderLimit MeasureUP MeasureBasic
  MeasureContinuityAbove ExtendedRealReciprocalBounds PositiveRightOrderLimit
  RadialRatioZero.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.


Section CurrentSliceBandLimits.
Variable R:realType.
Variable X:choiceType.
Variables (v:X->R) (r:R).
Variables mu nu:set X->\bar R.
Hypotheses (hm:is_measure mu) (hn:is_measure nu).
Hypotheses (hmuFinite:(mu setT< +oo)%E) (hnuFinite:(nu setT< +oo)%E).
Hypothesis hmuBand:forall h:R,measure_measurable mu [set x|(r<v x<r+h)%R].
Hypothesis hnuBand:forall h:R,measure_measurable nu [set x|(r<v x<r+h)%R].

(** Source for [current_slice_band_measure_right_zero]: the original
    variation along the open annular strips in Federer 4.2.1 tends to zero
    as the positive strip width tends to zero. *)
Theorem current_slice_band_measure_right_zero:
  positive_right_extended_order_limit
    (fun h:R=>(mu [set x|(r<v x<r+h)%R])%E) 0%E.
Proof.
have hSingle (eta:set X->\bar R) (heta:is_measure eta)
    (hfinite:(eta setT< +oo)%E)
    (hband:forall h:R,measure_measurable eta [set x|(r<v x<r+h)%R]):
  positive_right_extended_order_limit
    (fun h:R=>(eta [set x|(r<v x<r+h)%R])%E) 0%E.
  pose F n:=[set x|(r<v x<r+((n.+1%:R:R))^-1)%R].
  have hMono i j:(i<=j)%N->F j `<=` F i.
    move=>hij.
    have hInverse:(((j.+1%:R:R))^-1<=((i.+1%:R:R))^-1)%R.
      rewrite lef_pV2 ;
        [by rewrite ler_nat -[i.+1]addn1 -[j.+1]addn1 leq_add2r|..].
      by change (0<(j.+1%:R : R))%R;rewrite ltr0n.
      by change (0<(i.+1%:R : R))%R;rewrite ltr0n.
    move=>x /andP[hxLow hxHigh];apply/andP;split=>//.
    have hShift:(r+((j.+1%:R:R))^-1<=r+((i.+1%:R:R))^-1)%R.
      exact:lerD (lexx _) hInverse.
    exact:lt_le_trans hxHigh hShift.
  have hIntersection:(\bigcap_n F n)=set0.
    apply/seteqP;split.
    - move=>x hx.
      have hvx:(r<v x)%R:=((andP (hx 0%N Logic.I)).1).
      have hGap:(0<v x-r)%R by lra.
      have [i hi]:=positive_reciprocal_nat_small hGap.
      have hiBand:=hx i Logic.I.
            have hCancel:(r+(v x-r)=v x) by ring.
      have hR:(r+((i.+1%:R:R))^-1<=r+(v x-r)).
        exact:lerD (lexx _) (ltW hi).
      have hBad:=lt_le_trans (andP hiBand).2 hR.
      by rewrite hCancel ltxx in hBad.
    - by [].
  apply:nonnegative_positive_right_limit_zero.
  - move=>h hh;exact:measure_nonnegative.
  - move=>e he.
    have hFirst:(eta (F 0%N)< +oo)%E.
      apply:le_lt_trans _ hfinite.
      exact:(@measure_mono R X eta heta _ _ (fun x hx=>Logic.I)).
    have hF n:measure_measurable eta (F n).
      exact:(hband ((n.+1%:R:R)^-1)).
    have hLimit:=@measure_continuity_above R X eta heta F hF hMono hFirst.
    rewrite hIntersection (measure_empty heta) in hLimit.
    have heE:(0<e%:E)%E by rewrite lte_fin.
    have [N hN]:=hLimit.2.2 e%:E heE.
    exists ((N.+1%:R:R)^-1);split;first by rewrite invr_gt0 ltr0n.
    move=>h hh hhd;apply:le_lt_trans _ (hN N (leqnn N)).
    apply:(@measure_mono R X eta heta)=>x /andP[hxLow hxHigh];apply/andP;split=>//.
        have hShift:(r+h<=r+((N.+1%:R:R))^-1).
      exact:lerD (lexx _) (ltW hhd).
    exact:lt_le_trans hxHigh hShift.
exact:hSingle mu hm hmuFinite hmuBand.
Qed.

End CurrentSliceBandLimits.

Section CurrentSliceBandPairLimits.
Variable R:realType.
Variable X:choiceType.
Variables (v:X->R) (r:R).
Variables mu nu:set X->\bar R.
Hypotheses (hm:is_measure mu) (hn:is_measure nu).
Hypotheses (hmuFinite:(mu setT< +oo)%E) (hnuFinite:(nu setT< +oo)%E).
Hypothesis hmuBand:forall h:R,measure_measurable mu [set x|(r<v x<r+h)%R].
Hypothesis hnuBand:forall h:R,measure_measurable nu [set x|(r<v x<r+h)%R].

(** Source for [current_slice_band_pair_measure_right_zero]: the sum of the
    two variation measures on the printed open strips has the same limit. *)
Theorem current_slice_band_pair_measure_right_zero:
  positive_right_extended_order_limit
    (fun h:R=>(mu [set x|(r<v x<r+h)%R]+nu [set x|(r<v x<r+h)%R])%E) 0%E.
Proof.
have hMu:=@current_slice_band_measure_right_zero R X v r mu hm hmuFinite hmuBand.
have hNu:=@current_slice_band_measure_right_zero R X v r nu hn hnuFinite hnuBand.
apply:nonnegative_positive_right_limit_zero.
- move=>h hh;apply:adde_ge0;[exact:measure_nonnegative hm _|exact:measure_nonnegative hn _].
- move=>e he.
  pose half:R:=e/2.
  have heHalf:(0<half)%R by rewrite /half;lra.
  destruct hMu as [hMuLow hMuUp].
  destruct hNu as [hNuLow hNuUp].
  have [c [hc hC]]:=hNuUp half%:E heHalf.
  have [d [hd hD]]:=hMuUp half%:E heHalf.
  exists (Num.min c d);split;first by rewrite lt_min hc hd.
  move=>h hh hs;rewrite lt_min in hs;case:(andP hs)=>hcSmall hdSmall.
  have hHalfId:(half+half=e) by rewrite /half;field;lra.
  have hEHalf:(e%:E=(half+half)%:E)%E.
    exact:esym (congr1 (fun x:R=>x%:E) hHalfId).
  by rewrite hEHalf EFinD;exact:lteD (hD h hh hdSmall) (hC h hh hcSmall).
Qed.

End CurrentSliceBandPairLimits.
